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

public import Papers.arxiv_2102_08508.OddSingleCycle

import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Toeplitz Invariance of Cyclic Factor Counts and Laurent Substitution Bridge

This module proves two ingredients for Section 4 (Theorem 4.1, `\label{RS}`) of Tongyuan Zhao,
Yue Sun, and Feng Zhao, *Refined Eulerian numbers and ballot permutations* (`arXiv:2102.08508v1`)
under standard Lean axioms:

1. Toeplitz shift invariance $p_{n,d}(i, j) = p_{n,d}(i + 1, j + 1) = p_{n,d}(1, j - i + 1)$ of
   the odd-order cyclic factor counts via conjugation by the cyclic shift on $\{1, \dots, n - 1\}$
   fixing $n$.
2. Compatibility of the formal substitution `evalXYZInvY` sending $(t, x, y) \mapsto
   (t, x y z, 1/y)$ with the Laurent-series ring homomorphism `laurentSubstXYZInvY` under the
   injective embedding `toLaurentVar2Of4`.

## Main declarations

* `Papers.«arxiv-2102.08508».oddCycleFactorCount_succ_succ`: cyclic-shift invariance
  $p_{n,d}(i, j) = p_{n,d}(i + 1, j + 1)$ for $n \ge 3$ and $1 \le i, j \le n - 2$.
* `Papers.«arxiv-2102.08508».oddCycleFactorCount_toeplitz`: Toeplitz reduction
  $p_{n,d}(i, j) = p_{n,d}(1, j - i + 1)$ for $1 \le i < j \le n - 1$.
* `Papers.«arxiv-2102.08508».toLaurentVar2Of4_evalXYZInvY`: Laurent evaluation bridge for
  $(t, x, y) \mapsto (t, x y z, 1/y)$ on series supported on $j \le n$.

## Source correspondence

* `main.tex` (`arXiv:2102.08508v1`, Section 1, line 228, and
  Section 4, Theorem 4.1 `\label{RS}`, lines 826–841).
-/

public section

namespace Papers.arxiv_2102_08508

open MvPowerSeries Equiv Equiv.Perm
open scoped LaurentPolynomial

/-! ### 1. Cyclic-shift conjugation and Toeplitz invariance of $p_{n,d}(i, j)$ -/

private lemma perm_inv_apply {N : ℕ} (τ : Perm (Fin N)) (x : Fin N) : τ⁻¹ (τ x) = x := by
  simp

private lemma perm_apply_inv {N : ℕ} (τ : Perm (Fin N)) (x : Fin N) : τ (τ⁻¹ x) = x := by
  simp

private lemma conj_apply {N : ℕ} (τ σ : Perm (Fin N)) (x : Fin N) :
    (τ * σ * τ⁻¹) (τ x) = τ (σ x) := by
  simp [Perm.inv_def]

private lemma conj_pow_apply {N : ℕ} (τ σ : Perm (Fin N)) (k : ℕ) (x : Fin N) :
    ((τ * σ * τ⁻¹) ^ k) (τ x) = τ ((σ ^ k) x) := by
  rw [conj_pow_perm, Perm.mul_apply, Perm.mul_apply, perm_inv_apply]

private lemma orbitFinset_conj {N : ℕ} (τ σ : Perm (Fin N)) (x : Fin N) :
    orbitFinset (τ * σ * τ⁻¹) (τ x) = (orbitFinset σ x).map τ.toEmbedding := by
  ext y
  simp only [mem_orbitFinset_iff, Finset.mem_map, Equiv.coe_toEmbedding]
  refine ⟨fun hsc ↦ ?_, fun ⟨z, hsc, hzy⟩ ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := hsc.exists_nat_pow_eq
    rw [conj_pow_apply]
    exact ⟨(σ ^ k) x, ⟨k, by simp⟩, rfl⟩
  · obtain ⟨k, rfl⟩ := hsc.exists_nat_pow_eq
    exact ⟨k, by rw [zpow_natCast, conj_pow_apply, hzy]⟩

private lemma orbitSet_conj {N : ℕ} (τ σ : Perm (Fin N)) :
    orbitSet (τ * σ * τ⁻¹) = (orbitSet σ).image (fun c ↦ c.map τ.toEmbedding) := by
  ext c
  simp only [mem_orbitSet_iff, Finset.mem_image]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨orbitFinset σ (τ⁻¹ y), ⟨τ⁻¹ y, rfl⟩, ?_⟩
    rw [← orbitFinset_conj τ σ (τ⁻¹ y), perm_apply_inv, hy]
  · rintro ⟨c₀, ⟨x, rfl⟩, rfl⟩
    exact ⟨τ x, orbitFinset_conj τ σ x⟩

private lemma isOddOrder_conj_iff {N : ℕ} (τ σ : Perm (Fin N)) :
    IsOddOrder (τ * σ * τ⁻¹) ↔ IsOddOrder σ := by
  simp only [isOddOrder_iff, orbitSet_conj, Finset.mem_image]
  constructor
  · intro h c hc
    simpa using h (c.map τ.toEmbedding) ⟨c, hc, rfl⟩
  · rintro h _ ⟨c, hc, rfl⟩
    simpa using h c hc

private lemma hasCyclicFactor_conj_iff {N : ℕ} (τ σ : Perm (Fin N)) (a b c : Fin N) :
    HasCyclicFactor (τ * σ * τ⁻¹) [τ a, τ b, τ c] ↔ HasCyclicFactor σ [a, b, c] := by
  simp only [hasCyclicFactor_triple_iff, conj_apply, ne_eq, τ.injective.eq_iff]

private lemma mem_orbit_apply_iff {N : ℕ} {σ : Perm (Fin N)} {c : Finset (Fin N)}
    (hc : c ∈ orbitSet σ) (x : Fin N) : σ x ∈ c ↔ x ∈ c := by
  obtain ⟨x₀, rfl⟩ := (mem_orbitSet_iff σ c).mp hc
  rw [mem_orbitFinset_iff, mem_orbitFinset_iff, sameCycle_apply_right]

private lemma mem_orbit_inv_apply_iff {N : ℕ} {σ : Perm (Fin N)} {c : Finset (Fin N)}
    (hc : c ∈ orbitSet σ) (x : Fin N) : σ⁻¹ x ∈ c ↔ x ∈ c := by
  have h := mem_orbit_apply_iff hc (σ⁻¹ x)
  rw [perm_apply_inv] at h
  exact h.symm

private def rotFixLast (r : ℕ) : Perm (Fin (r + 3)) :=
  liftFixLast (finRotate (r + 2))

private lemma rotFixLast_last (r : ℕ) :
    rotFixLast r (Fin.last (r + 2)) = Fin.last (r + 2) :=
  liftFixLast_last _

private lemma rotFixLast_penult (r : ℕ) :
    rotFixLast r (Fin.last (r + 1)).castSucc = 0 := by
  rw [rotFixLast, liftFixLast_castSucc, finRotate_last]
  rfl

private lemma val_rotFixLast_of_lt {r : ℕ} {x : Fin (r + 3)} (hx : (x : ℕ) < r + 1) :
    (rotFixLast r x : ℕ) = (x : ℕ) + 1 := by
  let y : Fin (r + 2) := ⟨(x : ℕ), by omega⟩
  have hxy : x = y.castSucc := Fin.ext rfl
  have hne : y ≠ Fin.last (r + 1) := fun h ↦ by
    have hv : (y : ℕ) = r + 1 := congr_arg Fin.val h
    dsimp [y] at hv; omega
  rw [hxy, rotFixLast, liftFixLast_castSucc, Fin.val_castSucc, coe_finRotate_of_ne_last hne]
  rfl

private lemma rotFixLast_lt_iff_of_ne {r : ℕ} {a b : Fin (r + 3)}
    (ha : a ≠ (Fin.last (r + 1)).castSucc) (hb : b ≠ (Fin.last (r + 1)).castSucc) :
    rotFixLast r a < rotFixLast r b ↔ a < b := by
  have ha_ne : (a : ℕ) ≠ r + 1 := fun h ↦ ha (Fin.ext h)
  have hb_ne : (b : ℕ) ≠ r + 1 := fun h ↦ hb (Fin.ext h)
  have ha_ub := a.isLt
  have hb_ub := b.isLt
  by_cases ha_lt : (a : ℕ) < r + 1 <;> by_cases hb_lt : (b : ℕ) < r + 1
  · rw [Fin.lt_def, Fin.lt_def, val_rotFixLast_of_lt ha_lt, val_rotFixLast_of_lt hb_lt]
    omega
  · have hbL : b = Fin.last (r + 2) := Fin.ext (by simp; omega)
    rw [hbL, rotFixLast_last, Fin.lt_def, Fin.lt_def, val_rotFixLast_of_lt ha_lt, Fin.val_last]
    omega
  · have haL : a = Fin.last (r + 2) := Fin.ext (by simp; omega)
    rw [haL, rotFixLast_last, Fin.lt_def, Fin.lt_def, val_rotFixLast_of_lt hb_lt, Fin.val_last]
    omega
  · have haL : a = Fin.last (r + 2) := Fin.ext (by simp; omega)
    have hbL : b = Fin.last (r + 2) := Fin.ext (by simp; omega)
    simp [haL, hbL]

private lemma rotFixLast_penult_lt {r : ℕ} {a : Fin (r + 3)}
    (ha : a ≠ (Fin.last (r + 1)).castSucc) (haL : a ≠ Fin.last (r + 2)) :
    rotFixLast r (Fin.last (r + 1)).castSucc < rotFixLast r a ∧
      a < (Fin.last (r + 1)).castSucc := by
  have ha_lt : (a : ℕ) < r + 1 := by
    have := a.isLt
    have h1 : (a : ℕ) ≠ r + 1 := fun h ↦ ha (Fin.ext h)
    have h2 : (a : ℕ) ≠ r + 2 := fun h ↦ haL (Fin.ext h)
    omega
  rw [rotFixLast_penult, Fin.lt_def, Fin.lt_def, Fin.val_zero, val_rotFixLast_of_lt ha_lt]
  exact ⟨Nat.succ_pos _, ha_lt⟩

private lemma orbitDescent_ascent_conj_rotFixLast {r : ℕ} {σ : Perm (Fin (r + 3))}
    {c : Finset (Fin (r + 3))} (hc : c ∈ orbitSet σ)
    (hnoL : (Fin.last (r + 1)).castSucc ∈ c →
      σ (Fin.last (r + 1)).castSucc ≠ Fin.last (r + 2) ∧
        σ⁻¹ (Fin.last (r + 1)).castSucc ≠ Fin.last (r + 2)) :
    orbitDescentCount (rotFixLast r * σ * (rotFixLast r)⁻¹)
        (c.map (rotFixLast r).toEmbedding) = orbitDescentCount σ c ∧
      orbitAscentCount (rotFixLast r * σ * (rotFixLast r)⁻¹)
        (c.map (rotFixLast r).toEmbedding) = orbitAscentCount σ c := by
  let τ := rotFixLast r
  let w : Fin (r + 3) := (Fin.last (r + 1)).castSucc
  have hmap_des : orbitDescentCount (τ * σ * τ⁻¹) (c.map τ.toEmbedding) =
      (c.filter fun x ↦ τ (σ x) < τ x).card := by
    rw [orbitDescentCount_def, Finset.filter_map, Finset.card_map]
    exact congr_arg Finset.card (Finset.filter_congr fun x _ ↦ by simp [Function.comp_def])
  have hmap_asc : orbitAscentCount (τ * σ * τ⁻¹) (c.map τ.toEmbedding) =
      (c.filter fun x ↦ τ x < τ (σ x)).card := by
    rw [orbitAscentCount_def, Finset.filter_map, Finset.card_map]
    exact congr_arg Finset.card (Finset.filter_congr fun x _ ↦ by simp [Function.comp_def])
  rw [hmap_des, hmap_asc, orbitDescentCount_def, orbitAscentCount_def]
  by_cases hw : w ∈ c
  · by_cases hfix : σ w = w
    · have heq_f : ∀ x ∈ c, (τ (σ x) < τ x ↔ σ x < x) ∧ (τ x < τ (σ x) ↔ x < σ x) :=
        fun x hx ↦ by
          by_cases hxw : x = w
          · subst hxw; simp [hfix]
          · have hσx : σ x ≠ w := fun h ↦ hxw (σ.injective (h.trans hfix.symm))
            exact ⟨rotFixLast_lt_iff_of_ne hσx hxw, rotFixLast_lt_iff_of_ne hxw hσx⟩
      exact ⟨congr_arg Finset.card (Finset.filter_congr fun x hx ↦ (heq_f x hx).1),
        congr_arg Finset.card (Finset.filter_congr fun x hx ↦ (heq_f x hx).2)⟩
    · obtain ⟨hσw_neL, hu_neL⟩ := hnoL hw
      let u : Fin (r + 3) := σ⁻¹ w
      have hu_mem : u ∈ c := (mem_orbit_inv_apply_iff hc w).mpr hw
      have hσu : σ u = w := perm_apply_inv σ w
      have hu_ne_w : u ≠ w := fun h ↦ hfix (by rw [← h, hσu]; exact h.symm)
      have hpen_u : τ w < τ u ∧ u < w := rotFixLast_penult_lt hu_ne_w hu_neL
      have hpen_σw : τ w < τ (σ w) ∧ σ w < w := rotFixLast_penult_lt hfix hσw_neL
      obtain ⟨hτ_wu, hu_lt_w⟩ := hpen_u
      obtain ⟨hτ_wσw, hσw_lt_w⟩ := hpen_σw
      let R : Finset (Fin (r + 3)) := (c.erase w).erase u
      have hR_mono : ∀ x ∈ R, (τ (σ x) < τ x ↔ σ x < x) ∧ (τ x < τ (σ x) ↔ x < σ x) :=
        fun x hxR ↦ by
          have hxu : x ≠ u := (Finset.mem_erase.mp hxR).1
          have hxw : x ≠ w := (Finset.mem_erase.mp (Finset.mem_erase.mp hxR).2).1
          have hσx : σ x ≠ w := fun h ↦ hxu (by rw [← hσu] at h; exact σ.injective h)
          exact ⟨rotFixLast_lt_iff_of_ne hσx hxw, rotFixLast_lt_iff_of_ne hxw hσx⟩
      have hD_τ : (c.filter fun x ↦ τ (σ x) < τ x) = insert u (R.filter fun x ↦ σ x < x) := by
        ext x
        simp only [R, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        by_cases hxu : x = u
        · subst hxu
          exact iff_of_true ⟨hu_mem, hσu.symm ▸ hτ_wu⟩ (Or.inl rfl)
        · by_cases hxw : x = w
          · subst hxw
            exact iff_of_false (fun h ↦ not_lt_of_gt hτ_wσw h.2) (by simp [hxu])
          · simp only [ne_eq, hxu, hxw, not_false_eq_true, true_and, false_or]
            exact and_congr_right fun hxc ↦
              (hR_mono x (Finset.mem_erase.mpr ⟨hxu, Finset.mem_erase.mpr ⟨hxw, hxc⟩⟩)).1
      have hD_σ : (c.filter fun x ↦ σ x < x) = insert w (R.filter fun x ↦ σ x < x) := by
        ext x
        simp only [R, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        by_cases hxw : x = w
        · subst hxw
          exact iff_of_true ⟨hw, hσw_lt_w⟩ (Or.inl rfl)
        · by_cases hxu : x = u
          · subst hxu
            exact iff_of_false (fun h ↦ not_lt_of_gt hu_lt_w (hσu ▸ h.2)) (by simp [hxw])
          · simp only [ne_eq, hxw, hxu, not_false_eq_true, true_and, false_or]
      have hA_τ : (c.filter fun x ↦ τ x < τ (σ x)) = insert w (R.filter fun x ↦ x < σ x) := by
        ext x
        simp only [R, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        by_cases hxw : x = w
        · subst hxw
          exact iff_of_true ⟨hw, hτ_wσw⟩ (Or.inl rfl)
        · by_cases hxu : x = u
          · subst hxu
            exact iff_of_false (fun h ↦ not_lt_of_gt hτ_wu (hσu ▸ h.2)) (by simp [hxw])
          · simp only [ne_eq, hxw, hxu, not_false_eq_true, true_and, false_or]
            exact and_congr_right fun hxc ↦
              (hR_mono x (Finset.mem_erase.mpr ⟨hxu, Finset.mem_erase.mpr ⟨hxw, hxc⟩⟩)).2
      have hA_σ : (c.filter fun x ↦ x < σ x) = insert u (R.filter fun x ↦ x < σ x) := by
        ext x
        simp only [R, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        by_cases hxu : x = u
        · subst hxu
          exact iff_of_true ⟨hu_mem, hσu.symm ▸ hu_lt_w⟩ (Or.inl rfl)
        · by_cases hxw : x = w
          · subst hxw
            exact iff_of_false (fun h ↦ not_lt_of_gt hσw_lt_w h.2) (by simp [hxu])
          · simp only [ne_eq, hxu, hxw, not_false_eq_true, true_and, false_or]
      have hu_not : ∀ P : Fin (r + 3) → Prop, [DecidablePred P] → u ∉ R.filter P :=
        fun _ _ hm ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp hm).1).1 rfl
      have hw_not : ∀ P : Fin (r + 3) → Prop, [DecidablePred P] → w ∉ R.filter P :=
        fun _ _ hm ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp
          (Finset.mem_filter.mp hm).1).2).1 rfl
      rw [hD_τ, hD_σ, hA_τ, hA_σ, Finset.card_insert_of_notMem (hu_not _),
        Finset.card_insert_of_notMem (hw_not _), Finset.card_insert_of_notMem (hw_not _),
        Finset.card_insert_of_notMem (hu_not _)]
      exact ⟨rfl, rfl⟩
  · have heq_f : ∀ x ∈ c, (τ (σ x) < τ x ↔ σ x < x) ∧ (τ x < τ (σ x) ↔ x < σ x) :=
      fun x hx ↦ by
        have hxw : x ≠ w := fun h ↦ hw (h ▸ hx)
        have hσx : σ x ≠ w := fun h ↦ hw (h ▸ (mem_orbit_apply_iff hc x).mpr hx)
        exact ⟨rotFixLast_lt_iff_of_ne hσx hxw, rotFixLast_lt_iff_of_ne hxw hσx⟩
    exact ⟨congr_arg Finset.card (Finset.filter_congr fun x hx ↦ (heq_f x hx).1),
      congr_arg Finset.card (Finset.filter_congr fun x hx ↦ (heq_f x hx).2)⟩

private lemma spiroStat_conj_rotFixLast {r : ℕ} {σ : Perm (Fin (r + 3))} {a b : Fin (r + 3)}
    (ha : (a : ℕ) < r + 1) (hb : (b : ℕ) < r + 1)
    (hcf : HasCyclicFactor σ [a, Fin.last (r + 2), b]) :
    spiroStat (rotFixLast r * σ * (rotFixLast r)⁻¹) = spiroStat σ := by
  obtain ⟨_, _, _, hσa, hσL⟩ := (hasCyclicFactor_triple_iff σ a (Fin.last (r + 2)) b).mp hcf
  have hnoL : ∀ c ∈ orbitSet σ, (Fin.last (r + 1)).castSucc ∈ c →
      σ (Fin.last (r + 1)).castSucc ≠ Fin.last (r + 2) ∧
        σ⁻¹ (Fin.last (r + 1)).castSucc ≠ Fin.last (r + 2) := fun _ _ _ ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hwa : (Fin.last (r + 1)).castSucc = a := σ.injective (h.trans hσa.symm)
      have hv : r + 1 = (a : ℕ) := congr_arg Fin.val hwa
      omega
    · have hwb : (Fin.last (r + 1)).castSucc = b := by
        have := congr_arg σ h
        rwa [perm_apply_inv, hσL] at this
      have hv : r + 1 = (b : ℕ) := congr_arg Fin.val hwb
      omega
  rw [spiroStat_def, spiroStat_def, orbitSet_conj,
    Finset.sum_image (fun _ _ _ _ h ↦ Finset.map_injective _ h)]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  obtain ⟨hd, ha'⟩ := orbitDescent_ascent_conj_rotFixLast hc (hnoL c hc)
  rw [hd, ha']

/-- Cyclic-shift invariance of the odd-order cyclic factor counts: for $n \ge 3$ and
$1 \le i, j \le n - 2$, $p_{n,d}(i, j) = p_{n,d}(i + 1, j + 1)$. -/
theorem oddCycleFactorCount_succ_succ {n d i j : ℤ} (hn : 3 ≤ n)
    (hi1 : 1 ≤ i) (hin : i ≤ n - 2) (hj1 : 1 ≤ j) (hjn : j ≤ n - 2) :
    oddCycleFactorCount n d i j = oddCycleFactorCount n d (i + 1) (j + 1) := by
  by_cases hd0 : 0 ≤ d
  · lift n to ℕ using (by omega)
    lift d to ℕ using hd0
    lift i to ℕ using (by omega)
    lift j to ℕ using (by omega)
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = r + 3 := ⟨n - 3, by omega⟩
    rw [show (i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) by push_cast; rfl,
      show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by push_cast; rfl,
      oddCycleFactorCount_natCast (by omega) d (by omega) (by omega) (by omega) (by omega),
      oddCycleFactorCount_natCast (by omega) d (by omega) (by omega) (by omega) (by omega)]
    let τ := rotFixLast r
    let a : Fin (r + 3) := ⟨i - 1, by omega⟩
    let b : Fin (r + 3) := ⟨j - 1, by omega⟩
    have ha_lt : (a : ℕ) < r + 1 := by dsimp [a]; omega
    have hb_lt : (b : ℕ) < r + 1 := by dsimp [b]; omega
    have hτa : τ a = ⟨i + 1 - 1, by omega⟩ :=
      Fin.ext (by rw [val_rotFixLast_of_lt ha_lt]; dsimp [a]; omega)
    have hτb : τ b = ⟨j + 1 - 1, by omega⟩ :=
      Fin.ext (by rw [val_rotFixLast_of_lt hb_lt]; dsimp [b]; omega)
    have hL_eq : (⟨r + 3 - 1, by omega⟩ : Fin (r + 3)) = Fin.last (r + 2) :=
      Fin.ext (by simp)
    have hτL : τ (Fin.last (r + 2)) = Fin.last (r + 2) := rotFixLast_last r
    rw [hL_eq]
    refine Finset.card_bij (fun σ _ ↦ τ * σ * τ⁻¹) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, mem_oddOrderPermFinset_iff] at hσ ⊢
      refine ⟨(isOddOrder_conj_iff τ σ).mpr hσ.1,
        (spiroStat_conj_rotFixLast ha_lt hb_lt hσ.2.2).trans hσ.2.1, ?_⟩
      rw [← hτa, ← hτL, ← hτb]
      exact (hasCyclicFactor_conj_iff τ σ a (Fin.last (r + 2)) b).mpr hσ.2.2
    · intro σ₁ _ σ₂ _ h
      calc σ₁ = τ⁻¹ * (τ * σ₁ * τ⁻¹) * τ := by simp [mul_assoc]
        _ = τ⁻¹ * (τ * σ₂ * τ⁻¹) * τ := by rw [h]
        _ = σ₂ := by simp [mul_assoc]
    · intro ρ hρ
      simp only [Finset.mem_filter, mem_oddOrderPermFinset_iff] at hρ
      let σ : Perm (Fin (r + 3)) := τ⁻¹ * ρ * τ
      have hconj : τ * σ * τ⁻¹ = ρ := by simp [σ, mul_assoc]
      have hcf_σ : HasCyclicFactor σ [a, Fin.last (r + 2), b] := by
        apply (hasCyclicFactor_conj_iff τ σ a (Fin.last (r + 2)) b).mp
        rw [hconj, hτa, hτL, hτb]
        exact hρ.2.2
      refine ⟨σ, Finset.mem_filter.mpr ⟨(mem_oddOrderPermFinset_iff σ).mpr
        ((isOddOrder_conj_iff τ σ).mp (hconj ▸ hρ.1)), ?_, hcf_σ⟩, hconj⟩
      rw [← spiroStat_conj_rotFixLast ha_lt hb_lt hcf_σ, hconj, hρ.2.1]
  · rw [oddCycleFactorCount_eq_zero_of_not_bounds (by omega),
      oddCycleFactorCount_eq_zero_of_not_bounds (by omega)]

private lemma oddCycleFactorCount_add_shift {n d u : ℤ} (hu2 : 2 ≤ u) (k : ℕ) :
    u + (k : ℤ) ≤ n - 1 →
      oddCycleFactorCount n d (1 + (k : ℤ)) (u + (k : ℤ)) = oddCycleFactorCount n d 1 u := by
  induction k with
  | zero => intro _; simp
  | succ m ih =>
    intro hle
    have hle' : u + (m : ℤ) + 1 ≤ n - 1 := by push_cast at hle; linarith
    have hstep := oddCycleFactorCount_succ_succ (n := n) (d := d)
      (i := 1 + (m : ℤ)) (j := u + (m : ℤ)) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show 1 + ((m + 1 : ℕ) : ℤ) = 1 + (m : ℤ) + 1 by push_cast; ring,
      show u + ((m + 1 : ℕ) : ℤ) = u + (m : ℤ) + 1 by push_cast; ring,
      ← hstep, ih (by omega)]

/-- Toeplitz property of the odd-order cyclic factor counts: for $1 \le i < j \le n - 1$,
$p_{n,d}(i, j) = p_{n,d}(1, j - i + 1)$. -/
theorem oddCycleFactorCount_toeplitz {n d i j : ℤ}
    (hi1 : 1 ≤ i) (hij : i < j) (hjn : j ≤ n - 1) :
    oddCycleFactorCount n d i j = oddCycleFactorCount n d 1 (j - i + 1) := by
  let k : ℕ := (i - 1).toNat
  have hk : (k : ℤ) = i - 1 := Int.toNat_of_nonneg (by omega)
  have h := oddCycleFactorCount_add_shift (n := n) (d := d) (u := j - i + 1) (by omega) k
    (by omega)
  rwa [show 1 + (k : ℤ) = i by omega, show j - i + 1 + (k : ℤ) = j by omega] at h

/-! ### 2. Laurent evaluation bridge for $(t, x, y) \mapsto (t, x y z, 1/y)$ -/

private lemma laurent_T_one_pow {R : Type*} [Semiring R] (k : ℕ) :
    (LaurentPolynomial.T 1 : R[T;T⁻¹]) ^ k = LaurentPolynomial.T (k : ℤ) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, ← LaurentPolynomial.T_add]
    congr 1

private lemma coeff_mul_T_nat {R : Type*} [Semiring R] (f : R[T;T⁻¹]) (n : ℕ) (w : ℤ) :
    (f * LaurentPolynomial.T (n : ℤ)).coeff w = f.coeff (w - (n : ℤ)) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [add_mul, hp, hq]
  | C_mul_T m a =>
    rw [LaurentPolynomial.mul_T_assoc, ← LaurentPolynomial.single_eq_C_mul_T,
      ← LaurentPolynomial.single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : m + (n : ℤ) = w
    · rw [ite_eq_left_iff.mpr fun hc ↦ (hc h).elim,
        ite_eq_left_iff.mpr fun hc ↦ (hc (by omega)).elim]
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h,
        ite_eq_right_iff.mpr fun hc ↦ absurd (by omega : m + (n : ℤ) = w) h]

private lemma coeff_laurentSubstXYZInvY {R : Type*} [CommRing R]
    (L : MvPowerSeries (Fin 2) R[T;T⁻¹]) (d n j : ℕ) :
    coeff (fin3 d n j) (laurentSubstXYZInvY R L) =
      if j = n then LaurentPolynomial.invert (coeff (fin2 d n) L) * LaurentPolynomial.T (n : ℤ)
      else 0 := by
  rw [laurentSubstXYZInvY_def]
  let a : Fin 2 → MvPowerSeries (Fin 3) R[T;T⁻¹] :=
    ![X 0, MvPowerSeries.C (LaurentPolynomial.T 1) * X 1 * X 2]
  have ha : HasSubst a := ⟨fun s ↦ by fin_cases s <;> simp [a], fun _ ↦ Set.toFinite _⟩
  change coeff (fin3 d n j)
    (MvPowerSeries.subst a (MvPowerSeries.map (LaurentPolynomial.invert (R := R)).toRingHom L)) = _
  rw [MvPowerSeries.coeff_subst ha]
  have hterm : ∀ u : Fin 2 →₀ ℕ,
      coeff (fin3 d n j) (u.prod fun s e ↦ a s ^ e) =
        if j = n ∧ u = fin2 d n then LaurentPolynomial.T (n : ℤ) else 0 := fun u ↦ by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hpow : (MvPowerSeries.C (LaurentPolynomial.T 1) * X 1 * X 2 :
        MvPowerSeries (Fin 3) R[T;T⁻¹]) ^ u 1 =
        MvPowerSeries.C (LaurentPolynomial.T (u 1 : ℤ)) *
          ((X 1 : MvPowerSeries (Fin 3) R[T;T⁻¹]) ^ u 1 *
            (X 2 : MvPowerSeries (Fin 3) R[T;T⁻¹]) ^ u 1) := by
      rw [mul_assoc, mul_pow, mul_pow, ← map_pow, laurent_T_one_pow]
    rw [hpow, mul_left_comm ((X 0 : MvPowerSeries (Fin 3) R[T;T⁻¹]) ^ u 0), coeff_C_mul,
      MvPowerSeries.X_pow_eq 0 (u 0), MvPowerSeries.X_pow_eq 1 (u 1),
      MvPowerSeries.X_pow_eq 2 (u 1), MvPowerSeries.monomial_mul_monomial,
      MvPowerSeries.monomial_mul_monomial, one_mul, one_mul,
      show Finsupp.single (0 : Fin 3) (u 0) +
          (Finsupp.single 1 (u 1) + Finsupp.single 2 (u 1)) = fin3 (u 0) (u 1) (u 1) by
        ext s; fin_cases s <;> simp,
      coeff_monomial, mul_ite, mul_one, mul_zero]
    by_cases h : j = n ∧ u = fin2 d n
    · rcases h with ⟨rfl, rfl⟩
      simp
    · rw [ite_eq_right_iff.mpr fun h1 ↦ absurd h1 h, ite_eq_right_iff.mpr]
      intro hfin
      obtain ⟨hd, hn, hj⟩ := fin3_inj.mp hfin
      exact (h ⟨hj.trans hn.symm, by rw [eq_fin2 u, hd, hn]⟩).elim
  by_cases hjn : j = n
  · subst hjn
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, finsum_eq_single _ (fin2 d j)]
    · rw [hterm, ite_eq_left_iff.mpr fun h ↦ (h ⟨rfl, rfl⟩).elim, smul_eq_mul, coeff_map]
      rfl
    · intro u hu
      rw [hterm, ite_eq_right_iff.mpr fun h ↦ absurd h.2 hu, smul_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjn]
    refine finsum_eq_zero_of_forall_eq_zero fun u ↦ ?_
    rw [hterm, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hjn, smul_zero]

/-- Any series `G : MvPowerSeries (Fin 3) R` supported on `j ≤ n` has polynomial dependence in
variable `2` ($y$) at each fixed `(d, n)`. -/
theorem hasPolynomialVar2_of_supp_le {R : Type*} [Semiring R] {G : MvPowerSeries (Fin 3) R}
    (hsupp : ∀ d n j, coeff (fin3 d n j) G ≠ 0 → j ≤ n) : HasPolynomialVar2 G :=
  (hasPolynomialVar2_def G).mpr fun d n ↦
    (Finset.finite_toSet (Finset.Iic n)).subset fun j hj ↦
      Finset.mem_coe.mpr (Finset.mem_Iic.mpr (hsupp d n j hj))

/-- Proof-irrelevance congruence for `toLaurentVar2`. -/
@[simp]
theorem toLaurentVar2_congr {R : Type*} [Semiring R] {G : MvPowerSeries (Fin 3) R}
    (h₁ h₂ : HasPolynomialVar2 G) : toLaurentVar2 h₁ = toLaurentVar2 h₂ := by
  ext m z
  rw [eq_fin2 m, coeff_toLaurentVar2]

/-- Bridge theorem: under `toLaurentVar2Of4`, the formal power series substitution `evalXYZInvY G`
coincides with the Laurent-series ring homomorphism `laurentSubstXYZInvY R` evaluating
$(t, x, T) \mapsto (t, x \cdot T \cdot z, T^{-1})$ whenever `G` is supported on $j \le n$. -/
theorem toLaurentVar2Of4_evalXYZInvY {R : Type*} [CommRing R] {G : MvPowerSeries (Fin 3) R}
    (hsupp : ∀ d n j, coeff (fin3 d n j) G ≠ 0 → j ≤ n)
    (hG : HasPolynomialVar2 G := hasPolynomialVar2_of_supp_le hsupp) :
    toLaurentVar2Of4 (hasPolynomialVar2Of4_evalXYZInvY G) =
      laurentSubstXYZInvY R (toLaurentVar2 hG) := by
  ext m' w
  rw [eq_fin3 m']
  set d := m' 0
  set n := m' 1
  set j := m' 2
  rw [coeff_toLaurentVar2Of4, coeff_laurentSubstXYZInvY]
  by_cases hjn : j = n
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hjn).elim, coeff_mul_T_nat, LaurentPolynomial.invert_apply,
      coeff_toLaurentVar2]
    by_cases hw0 : 0 ≤ w
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hw0).elim, coeff_evalXYZInvY]
      by_cases hwn : w ≤ (n : ℤ)
      · have hle : w.toNat ≤ n := by omega
        have hpos : 0 ≤ -(w - (n : ℤ)) := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hjn, hle⟩).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hpos).elim,
          show (-(w - (n : ℤ))).toNat = n - w.toNat by omega]
      · have hnle : ¬ (j = n ∧ w.toNat ≤ n) := by omega
        have hneg : ¬ 0 ≤ -(w - (n : ℤ)) := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnle,
          ite_eq_right_iff.mpr fun h ↦ absurd h hneg]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw0]
      have hpos : 0 ≤ -(w - (n : ℤ)) := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ (h hpos).elim]
      symm
      by_contra hne
      have hle := hsupp d n (-(w - (n : ℤ))).toNat hne
      omega
  · simp [hjn]

end Papers.arxiv_2102_08508

end
