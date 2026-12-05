module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Edin Husić, Aniket Murhekar,
   László Végh, "Tractable Fragments of the Maximum Nash Welfare Problem", arXiv:2112.10199,
   https://arxiv.org/abs/2112.10199. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10199.Defs
public import Papers.arxiv_2112_10199.PTAS
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fairness and Efficiency: PTAS + wwEF1 (Section 3.4)

This module formalizes Section 3.4 of Garg, Husić, Murhekar, and Végh,
*Tractable Fragments of the Maximum Nash Welfare Problem* (`arXiv:2112.10199`, `main.tex:387-455`):

* **Lemma 8** (`lem:nswinc`, `main.tex:397-425`): transferring a good from a wwEF1-envied agent `h`
  to a wwEF1-envious agent `i` never decreases weighted Nash welfare, and strictly increases it
  whenever `u_j > 0` and all agents other than `i` have positive utility.
* **Counterexample to literal Lemma 9 (`main.tex:430-452`)**: `extra_good_arbitrary_counterexample`
  exhibits a concrete 3-agent, 7-good instance where transferring an arbitrary good from the envied
  agent allows an agent who received an "extra good" in Round 1 to lose a good in Round 3.
* **Repaired Lemma 9 & Algorithm** (`wwEF1Repair`, `repaired_extra_good_no_loss`): selecting a
  minimum-value good `g ∈ x_h` when initiating each round and passing that same good `g` along the
  envy chain preserves the threshold invariant, prevents any agent who received an extra good from
  ever losing a good, and terminates in at most `m` rounds (`≤ n * m` transfers) at a complete
  wwEF1 allocation without decreasing Nash welfare.
* **Theorem 4** (`thm:ptasfair`, `main.tex:389-391`): `ptasFairSolve` composes `ptasSolve` with
  `wwEF1Repair` to compute a complete `(1 - ε)`-approximate MNW and wwEF1 allocation in
  `poly(n, (m + 1)^(O(1 / ε^2)))` Real-RAM operations.

## Main definitions

* `Papers.arxiv_2112_10199.transferGood`: reassign good `g` to agent `i` (erasing it from any
  other agent's bundle).
* `Papers.arxiv_2112_10199.wwEF1Repair`: polynomial-time smallest-good pass-along repair loop.
* `Papers.arxiv_2112_10199.ptasFairSolve`: PTAS followed by wwEF1 repair.

## Main results

* `nashWelfare_lt_transfer_of_wwEF1Envies`, `nashWelfare_le_transfer_of_wwEF1Envies`: Lemma 8.
* `extra_good_arbitrary_counterexample`: refutation of the literal arbitrary-good transfer claim.
* `repaired_extra_good_no_loss`, `wwEF1Repair_spec`: repaired Lemma 9 and loop correctness.
* `theorem_ptas_fair`: Theorem 4 (`thm:ptasfair`).
-/

public section

namespace Papers.arxiv_2112_10199

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Good transfer operation -/

/-- Reassign good `g` to agent `i`, removing `g` from every other agent's bundle. When
`g ∈ x.bundle h` and `i ≠ h`, this transfers `g` from `h` to `i` leaving all other bundles
unchanged. -/
def transferGood {n m : ℕ} (x : BundleAllocation n m) (i : Fin n) (g : Fin m) :
    BundleAllocation n m where
  bundle a := if a = i then insert g (x.bundle i) else (x.bundle a).erase g
  pairwiseDisjoint := by
    intro a b hab
    by_cases ha : a = i <;> by_cases hb : b = i
    · exact absurd (ha.trans hb.symm) hab
    · rw [ite_eq_left ha, ite_eq_right hb]
      refine Finset.disjoint_left.mpr fun j hja hjb => ?_
      rcases Finset.mem_insert.mp hja with rfl | hji
      · exact (Finset.mem_erase.mp hjb).1 rfl
      · exact Finset.disjoint_left.mp (ha ▸ x.pairwiseDisjoint hab) hji
          (Finset.mem_of_mem_erase hjb)
    · rw [ite_eq_right ha, ite_eq_left hb]
      refine Finset.disjoint_left.mpr fun j hja hjb => ?_
      rcases Finset.mem_insert.mp hjb with rfl | hji
      · exact (Finset.mem_erase.mp hja).1 rfl
      · exact Finset.disjoint_left.mp (hb ▸ x.pairwiseDisjoint hab)
          (Finset.mem_of_mem_erase hja) hji
    · rw [ite_eq_right ha, ite_eq_right hb]
      exact (x.pairwiseDisjoint hab).mono (Finset.erase_subset g _) (Finset.erase_subset g _)

/-- Bundle of the recipient after `transferGood x i g`. -/
@[simp] theorem transferGood_bundle_self {n m : ℕ} (x : BundleAllocation n m)
    (i : Fin n) (g : Fin m) :
    (transferGood x i g).bundle i = insert g (x.bundle i) := by
  simp [transferGood]

/-- Bundle of any non-recipient after `transferGood x i g`. -/
theorem transferGood_bundle_ne {n m : ℕ} (x : BundleAllocation n m)
    {i a : Fin n} (hai : a ≠ i) (g : Fin m) :
    (transferGood x i g).bundle a = (x.bundle a).erase g := by
  simp [transferGood, hai]

/-- Any agent distinct from both recipient `i` and previous owner `h` keeps its exact bundle. -/
theorem transferGood_bundle_other {n m : ℕ} {x : BundleAllocation n m}
    {h i a : Fin n} {g : Fin m} (hg : g ∈ x.bundle h) (hai : a ≠ i) (hah : a ≠ h) :
    (transferGood x i g).bundle a = x.bundle a := by
  rw [transferGood_bundle_ne x hai g]
  exact Finset.erase_eq_of_notMem (Finset.disjoint_left.mp (x.pairwiseDisjoint hah.symm) hg)

/-- Passing the same good `g` sequentially from `c` to `ℓ` equals transferring `g` directly to
`ℓ`. -/
theorem transferGood_transferGood {n m : ℕ} (x : BundleAllocation n m)
    (c ℓ : Fin n) (g : Fin m) :
    transferGood (transferGood x c g) ℓ g = transferGood x ℓ g := by
  ext a j
  simp only [transferGood]
  by_cases haℓ : a = ℓ <;> by_cases hac : a = c
  · subst haℓ; subst hac; simp
  · subst haℓ; simp [hac]
  · subst hac; simp [haℓ]
  · simp [haℓ, hac]

/-- `transferGood` preserves completeness of allocations. -/
theorem isComplete_transferGood {n m : ℕ} {x : BundleAllocation n m}
    (hx : x.IsComplete) (i : Fin n) (g : Fin m) :
    (transferGood x i g).IsComplete := by
  intro j
  by_cases hj : j = g
  · subst hj
    exact ⟨i, by simp⟩
  · obtain ⟨a, ha⟩ := hx j
    refine ⟨a, ?_⟩
    by_cases hai : a = i
    · subst hai; simp [ha]
    · rw [transferGood_bundle_ne x hai g]
      exact Finset.mem_erase.mpr ⟨hj, ha⟩

/-- Utility of an additive instance after transferring `g ∈ x.bundle h` to `i ≠ h`. -/
private theorem val_transfer_self {n m : ℕ} {I : WeightedInstance n m}
    (hadd : I.IsAdditive) {x : BundleAllocation n m}
    {h i : Fin n} {g : Fin m} (hg : g ∈ x.bundle h) (hih : i ≠ h) :
    I.val.val i ((transferGood x i g).bundle i) =
      I.val.val i (x.bundle i) + I.singleVal i g := by
  have hgnot : g ∉ x.bundle i := Finset.disjoint_left.mp (x.pairwiseDisjoint hih.symm) hg
  rw [transferGood_bundle_self, hadd i _, hadd i _, Finset.sum_insert hgnot, add_comm]

/-- Utility of the donor `h` after transferring `g ∈ x.bundle h` to `i ≠ h`. -/
private theorem val_transfer_donor {n m : ℕ} {I : WeightedInstance n m}
    (hid : I.IsIdentical) (hadd : I.IsAdditive) {x : BundleAllocation n m}
    {h i : Fin n} {g : Fin m} (hg : g ∈ x.bundle h) (hih : i ≠ h) :
    I.val.val h ((transferGood x i g).bundle h) =
      I.val.val h (x.bundle h) - I.singleVal i g := by
  have hsing : I.singleVal h g = I.singleVal i g := hid h i {g}
  rw [transferGood_bundle_ne x hih.symm g, hadd h _, hadd h _, ← hsing]
  have hsum := Finset.add_sum_erase (x.bundle h) (fun j => I.singleVal h j) hg
  linarith

/-! ### Lemma 8 (`lem:nswinc`, `main.tex:397-425`) -/

/-- No agent can wwEF1-envy itself. -/
theorem ne_of_wwEF1Envies {n m : ℕ} {I : WeightedInstance n m}
    {x : BundleAllocation n m} {i h : Fin n} (henv : I.WwEF1Envies x i h) :
    i ≠ h := by
  rintro rfl
  obtain ⟨⟨g, hg⟩, hlt⟩ := henv
  have h1 := hlt g hg
  have hnn : 0 ≤ I.singleVal i g / min (I.η i) (I.η i) :=
    div_nonneg (I.singleVal_nonneg i g) (by rw [min_self]; exact (I.η_pos i).le)
  linarith

/-- Under identical valuations, if `i` wwEF1-envies `h`, then removing any good
`g ∈ x.bundle h` leaves `h` with strictly larger weighted utility than `i` (and hence positive
utility). -/
theorem val_erase_div_gt_of_wwEF1Envies {n m : ℕ} {I : WeightedInstance n m}
    (hid : I.IsIdentical) {x : BundleAllocation n m}
    {i h : Fin n} (henv : I.WwEF1Envies x i h) {g : Fin m} (hg : g ∈ x.bundle h) :
    I.val.val i (x.bundle i) / I.η i <
      (I.val.val h (x.bundle h) - I.singleVal i g) / I.η h := by
  have h1 := henv.2 g hg
  rw [hid i h (x.bundle h)] at h1
  have hηh : 0 < I.η h := I.η_pos h
  have hmin_pos : 0 < min (I.η i) (I.η h) := lt_min (I.η_pos i) hηh
  have hdiv : I.singleVal i g / I.η h ≤ I.singleVal i g / min (I.η i) (I.η h) := by
    rcases (I.singleVal_nonneg i g).eq_or_lt with h0 | hpos
    · rw [← h0, zero_div, zero_div]
    · exact div_le_div_of_nonneg_left hpos.le hmin_pos (min_le_right _ _)
  rw [sub_div]
  linarith

/-- Under identical additive valuations, any wwEF1-envied bundle contains at least `2` goods. -/
theorem card_ge_two_of_wwEF1Envies {n m : ℕ} {I : WeightedInstance n m}
    (hid : I.IsIdentical) (hadd : I.IsAdditive) {x : BundleAllocation n m}
    {i h : Fin n} (henv : I.WwEF1Envies x i h) :
    2 ≤ (x.bundle h).card := by
  obtain ⟨g, hg⟩ := henv.1
  by_contra hlt
  have hcard1 : (x.bundle h).card = 1 := by
    have hpos : 0 < (x.bundle h).card := Finset.card_pos.mpr ⟨g, hg⟩
    omega
  obtain ⟨g', hg'⟩ := Finset.card_eq_one.mp hcard1
  have hgg' : g = g' := Finset.mem_singleton.mp (hg' ▸ hg)
  subst hgg'
  have hgt := val_erase_div_gt_of_wwEF1Envies hid henv hg
  have hvh : I.val.val h (x.bundle h) = I.singleVal i g := by
    rw [hg', hadd h _, Finset.sum_singleton]; exact hid h i {g}
  rw [hvh, sub_self, zero_div] at hgt
  have hnn : 0 ≤ I.val.val i (x.bundle i) / I.η i :=
    div_nonneg (I.val_nonneg i _) (I.η_pos i).le
  linarith

/-- **Lemma 8** (`lem:nswinc`, `main.tex:397-425`): Under identical additive valuations, if agent
`i` wwEF1-envies agent `h`, `g ∈ x.bundle h` has positive value `u_g > 0`, and every agent other
than `i` has positive utility, then transferring `g` from `h` to `i` strictly increases weighted
Nash welfare. -/
theorem nashWelfare_lt_transfer_of_wwEF1Envies {n m : ℕ} {I : WeightedInstance n m}
    (hid : I.IsIdentical) (hadd : I.IsAdditive) {x : BundleAllocation n m}
    {i h : Fin n} (henv : I.WwEF1Envies x i h) {g : Fin m} (hg : g ∈ x.bundle h)
    (hug : 0 < I.singleVal i g)
    (hother_pos : ∀ k : Fin n, k ≠ i → 0 < I.val.val k (x.bundle k)) :
    I.nashWelfare x < I.nashWelfare (transferGood x i g) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ i))
  have hih : i ≠ h := ne_of_wwEF1Envies henv
  let x' := transferGood x i g
  have hv_i' : I.val.val i (x'.bundle i) = I.val.val i (x.bundle i) + I.singleVal i g :=
    val_transfer_self hadd hg hih
  have hv_h' : I.val.val h (x'.bundle h) = I.val.val h (x.bundle h) - I.singleVal i g :=
    val_transfer_donor hid hadd hg hih
  have hgt_h : I.val.val i (x.bundle i) / I.η i <
      (I.val.val h (x.bundle h) - I.singleVal i g) / I.η h :=
    val_erase_div_gt_of_wwEF1Envies hid henv hg
  have hvh'_pos : 0 < I.val.val h (x'.bundle h) := by
    rw [hv_h']
    have hnn : 0 ≤ I.val.val i (x.bundle i) / I.η i :=
      div_nonneg (I.val_nonneg i _) (I.η_pos i).le
    have hpos_div : 0 < (I.val.val h (x.bundle h) - I.singleVal i g) / I.η h :=
      lt_of_le_of_lt hnn hgt_h
    exact (div_pos_iff_of_pos_right (I.η_pos h)).mp hpos_div
  -- Case 0: `v_i(x_i) = 0`: then `NW(x) = 0 < NW(x')`.
  rcases (I.val_nonneg i (x.bundle i)).eq_or_lt with hvi0 | hvi_pos
  · have hnw0 : I.nashWelfare x = 0 := I.nashWelfare_eq_zero_of_exists_zero ⟨i, hvi0.symm⟩
    rw [hnw0]
    refine (I.nashWelfare_pos_iff x').mpr ⟨hn, fun k => ?_⟩
    by_cases hki : k = i
    · subst hki; rw [hv_i', ← hvi0, zero_add]; exact hug
    · by_cases hkh : k = h
      · subst hkh; exact hvh'_pos
      · rw [transferGood_bundle_other hg hki hkh]; exact hother_pos k hki
  -- Main case: all agents have positive utility in `x` and `x'`.
  · set vi := I.val.val i (x.bundle i)
    set vh := I.val.val h (x.bundle h)
    set u := I.singleVal i g
    set ηi := I.η i
    set ηh := I.η h
    have hvh_pos : 0 < vh := hother_pos h hih.symm
    have hηi_pos : 0 < ηi := I.η_pos i
    have hηh_pos : 0 < ηh := I.η_pos h
    have hvi'_pos : 0 < vi + u := by linarith
    have hvh'_pos' : 0 < vh - u := hv_h' ▸ hvh'_pos
    have h_env_g : vi / ηi < vh / ηh - u / min ηi ηh := by
      have := henv.2 g hg
      rwa [hid i h (x.bundle h)] at this
    -- Core two-agent product inequality: `vi^ηi * vh^ηh < (vi + u)^ηi * (vh - u)^ηh`.
    have hpair : vi ^ ηi * vh ^ ηh < (vi + u) ^ ηi * (vh - u) ^ ηh := by
      have hdiv_eq : (vi + u) ^ ηi * (vh - u) ^ ηh / (vi ^ ηi * vh ^ ηh) =
          (1 + u / vi) ^ ηi * (1 - u / vh) ^ ηh := by
        have h1 : (vi + u) ^ ηi / vi ^ ηi = (1 + u / vi) ^ ηi := by
          rw [← Real.div_rpow hvi'_pos.le hvi_pos.le, add_div, div_self hvi_pos.ne']
        have h2 : (vh - u) ^ ηh / vh ^ ηh = (1 - u / vh) ^ ηh := by
          rw [← Real.div_rpow hvh'_pos'.le hvh_pos.le, sub_div, div_self hvh_pos.ne']
        rw [← h1, ← h2, div_mul_div_comm]
      suffices hratio : 1 < (1 + u / vi) ^ ηi * (1 - u / vh) ^ ηh by
        have hden : 0 < vi ^ ηi * vh ^ ηh :=
          mul_pos (Real.rpow_pos_of_pos hvi_pos _) (Real.rpow_pos_of_pos hvh_pos _)
        rw [← hdiv_eq, one_lt_div hden] at hratio
        exact hratio
      have h1u_pos : 0 < 1 + u / vi := by positivity
      have h1v_pos : 0 < 1 - u / vh := by
        rw [sub_pos, div_lt_one hvh_pos]; linarith
      by_cases hη : ηh ≤ ηi
      · -- Case 1 (`main.tex:410-415`): `η_i ≥ η_h`.
        have hmin : min ηi ηh = ηh := min_eq_right hη
        rw [hmin] at h_env_g
        have hr : 1 ≤ ηi / ηh := (one_le_div hηh_pos).mpr hη
        have hbern : 1 + (ηi / ηh) * (u / vi) ≤ (1 + u / vi) ^ (ηi / ηh) :=
          WeightedInstance.one_add_mul_le_rpow
            (lt_trans (by norm_num : (-1 : ℝ) < 0) (by positivity)) hr
        have halg : 1 < (1 + (ηi / ηh) * (u / vi)) * (1 - u / vh) := by
          have hdiff : (1 + (ηi / ηh) * (u / vi)) * (1 - u / vh) - 1 =
              u * (ηi * (vh - u) - ηh * vi) / (ηh * vi * vh) := by
            field_simp [hηh_pos.ne', hvi_pos.ne', hvh_pos.ne']
            ring
          have hnum : 0 < ηi * (vh - u) - ηh * vi := by
            have hlt' : vi / ηi < (vh - u) / ηh := by rwa [sub_div]
            rw [div_lt_div_iff₀ hηi_pos hηh_pos] at hlt'
            linarith
          have hpos_diff : 0 < u * (ηi * (vh - u) - ηh * vi) / (ηh * vi * vh) := by positivity
          linarith
        have hpow_gt1 : 1 < (1 + u / vi) ^ (ηi / ηh) * (1 - u / vh) :=
          lt_of_lt_of_le halg (mul_le_mul_of_nonneg_right hbern h1v_pos.le)
        have hrpow := Real.rpow_lt_rpow zero_le_one hpow_gt1 hηh_pos
        rw [Real.one_rpow, Real.mul_rpow (Real.rpow_nonneg h1u_pos.le _) h1v_pos.le,
          ← Real.rpow_mul h1u_pos.le, div_mul_cancel₀ _ hηh_pos.ne'] at hrpow
        exact hrpow
      · -- Case 2 (`main.tex:417-422`): `η_i < η_h`.
        push Not at hη
        have hmin : min ηi ηh = ηi := min_eq_left hη.le
        rw [hmin] at h_env_g
        have hr : 1 ≤ ηh / ηi := (one_le_div hηi_pos).mpr hη.le
        have hneg : -1 < -(u / vh) := by
          have : u / vh < 1 := (div_lt_one hvh_pos).mpr (by linarith)
          linarith
        have hbern : 1 + (ηh / ηi) * (-(u / vh)) ≤ (1 + -(u / vh)) ^ (ηh / ηi) :=
          WeightedInstance.one_add_mul_le_rpow hneg hr
        have hbern' : 1 - (ηh / ηi) * (u / vh) ≤ (1 - u / vh) ^ (ηh / ηi) := by
          convert hbern using 1; ring
        have halg : 1 < (1 + u / vi) * (1 - (ηh / ηi) * (u / vh)) := by
          have hdiff : (1 + u / vi) * (1 - (ηh / ηi) * (u / vh)) - 1 =
              u * (ηi * vh - ηh * (vi + u)) / (ηi * vi * vh) := by
            field_simp [hηi_pos.ne', hvi_pos.ne', hvh_pos.ne']
            ring
          have hnum : 0 < ηi * vh - ηh * (vi + u) := by
            have hlt' : (vi + u) / ηi < vh / ηh := by rw [add_div]; linarith
            rw [div_lt_div_iff₀ hηi_pos hηh_pos] at hlt'
            linarith
          have hpos_diff : 0 < u * (ηi * vh - ηh * (vi + u)) / (ηi * vi * vh) := by positivity
          linarith
        have hpow_gt1 : 1 < (1 + u / vi) * (1 - u / vh) ^ (ηh / ηi) :=
          lt_of_lt_of_le halg (mul_le_mul_of_nonneg_left hbern' h1u_pos.le)
        have hrpow := Real.rpow_lt_rpow zero_le_one hpow_gt1 hηi_pos
        rw [Real.one_rpow, Real.mul_rpow h1u_pos.le (Real.rpow_nonneg h1v_pos.le _),
          ← Real.rpow_mul h1v_pos.le, div_mul_cancel₀ _ hηi_pos.ne'] at hrpow
        exact hrpow
    -- Multiply by the positive product over `k ∉ {i, h}` and take `1 / totalWeight` power.
    rw [I.nashWelfare_eq_of_pos hn, I.nashWelfare_eq_of_pos hn]
    refine Real.rpow_lt_rpow
      (Finset.prod_nonneg fun k _ => Real.rpow_nonneg (I.val_nonneg k _) _) ?_
      (by have := I.totalWeight_pos hn; positivity)
    let rest : Finset (Fin n) := (Finset.univ.erase i).erase h
    have hhi : h ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hih.symm, Finset.mem_univ h⟩
    have hsplit : ∀ y : BundleAllocation n m,
        ∏ k : Fin n, (I.val.val k (y.bundle k)) ^ (I.η k) =
          ((I.val.val i (y.bundle i)) ^ ηi * (I.val.val h (y.bundle h)) ^ ηh) *
            ∏ k ∈ rest, (I.val.val k (y.bundle k)) ^ (I.η k) := fun y => by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) _ hhi, mul_assoc]
    rw [hsplit x, hsplit x']
    have hrest_eq : ∏ k ∈ rest, (I.val.val k (x'.bundle k)) ^ (I.η k) =
        ∏ k ∈ rest, (I.val.val k (x.bundle k)) ^ (I.η k) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hkh : k ≠ h := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      rw [transferGood_bundle_other hg hki hkh]
    have hrest_pos : 0 < ∏ k ∈ rest, (I.val.val k (x.bundle k)) ^ (I.η k) := by
      refine Finset.prod_pos fun k hk => ?_
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      exact Real.rpow_pos_of_pos (hother_pos k hki) _
    rw [hrest_eq, hv_i', hv_h']
    exact mul_lt_mul_of_pos_right hpair hrest_pos

/-- Corollary of Lemma 8 when `0 < NW(x)` and `0 < u_g`: transferring `g ∈ x.bundle h` to an
envious agent `i` strictly increases Nash welfare. -/
theorem nashWelfare_lt_transfer_of_pos {n m : ℕ} {I : WeightedInstance n m}
    (hid : I.IsIdentical) (hadd : I.IsAdditive) {x : BundleAllocation n m}
    {i h : Fin n} (henv : I.WwEF1Envies x i h) {g : Fin m} (hg : g ∈ x.bundle h)
    (hug : 0 < I.singleVal i g) (hnw : 0 < I.nashWelfare x) :
    I.nashWelfare x < I.nashWelfare (transferGood x i g) :=
  nashWelfare_lt_transfer_of_wwEF1Envies hid hadd henv hg hug
    (fun k _ => ((I.nashWelfare_pos_iff x).mp hnw).2 k)

/-- Unconditional monotonicity corollary of Lemma 8: transferring any good `g ∈ x.bundle h` from a
wwEF1-envied agent `h` to a wwEF1-envious agent `i` never decreases weighted Nash welfare (even
when `u_g = 0` or some agent has zero utility). -/
theorem nashWelfare_le_transfer_of_wwEF1Envies {n m : ℕ} {I : WeightedInstance n m}
    (hid : I.IsIdentical) (hadd : I.IsAdditive) {x : BundleAllocation n m}
    {i h : Fin n} (henv : I.WwEF1Envies x i h) {g : Fin m} (hg : g ∈ x.bundle h) :
    I.nashWelfare x ≤ I.nashWelfare (transferGood x i g) := by
  have hih : i ≠ h := ne_of_wwEF1Envies henv
  rcases (I.singleVal_nonneg i g).eq_or_lt with hu0 | hug
  · apply I.nashWelfare_mono
    intro k
    by_cases hki : k = i
    · subst hki; rw [val_transfer_self hadd hg hih, ← hu0, add_zero]
    · by_cases hkh : k = h
      · subst hkh; rw [val_transfer_donor hid hadd hg hih, ← hu0, sub_zero]
      · rw [transferGood_bundle_other hg hki hkh]
  · by_cases hpos : ∀ k : Fin n, k ≠ i → 0 < I.val.val k (x.bundle k)
    · exact (nashWelfare_lt_transfer_of_wwEF1Envies hid hadd henv hg hug hpos).le
    · push Not at hpos
      obtain ⟨k, _, hk_le⟩ := hpos
      have hk0 : I.val.val k (x.bundle k) = 0 := le_antisymm hk_le (I.val_nonneg k _)
      rw [I.nashWelfare_eq_zero_of_exists_zero ⟨k, hk0⟩]
      exact I.nashWelfare_nonneg _

/-! ### Counterexample to literal Lemma 9 (`main.tex:430-452`) -/

/-- Counterexample showing that the literal arbitrary-good transfer invariant of Lemma 9
(`main.tex:430-452`) fails: on 3 identical additive agents with weights `(1, 2, 2)` and 7 goods of
values `(1, 10, 10, 3, 3, 3, 2)`, starting from `x₀ = ({0}, {1}, {2,3,4,5,6})`:
1. In `x₀`, agent `1` is the minimum-ratio wwEF1-envious agent and wwEF1-envies agent `2`.
2. Transferring good `2` (value `10`) from `2` to `1` yields `x₁` where nobody wwEF1-envies `1`,
   so agent `1` receives an "extra good" (`|(x₁.bundle 1)| = 2 > 1`).
3. In `x₁`, agent `0` is the minimum-ratio wwEF1-envious agent and wwEF1-envies agent `2`.
4. Transferring good `6` (value `2`) from `2` to `0` yields `x₂` where nobody wwEF1-envies `0`.
5. In `x₂`, agent `2` is the unique wwEF1-envious agent and wwEF1-envies agent `1`, so any Round 3
   transfer shrinks agent `1`'s bundle back to size `1 < 2`. -/
theorem extra_good_arbitrary_counterexample :
    ∃ (I : WeightedInstance 3 7) (x₀ : BundleAllocation 3 7),
      I.IsIdentical ∧ I.IsAdditive ∧ x₀.IsComplete ∧
      -- Round 1: agent 1 is the min-ratio envious agent (`0` envies nobody, `1` envies `2`).
      (∀ b : Fin 3, ¬ I.WwEF1Envies x₀ 0 b) ∧
      I.WwEF1Envies x₀ 1 2 ∧
      ((2 : Fin 7) ∈ x₀.bundle 2) ∧
      -- After transferring good `2` from `2` to `1`, nobody envies `1` (`1` gets an extra good).
      let x₁ := transferGood x₀ 1 2
      (∀ a : Fin 3, ¬ I.WwEF1Envies x₁ a 1) ∧
      (x₀.bundle 1).card < (x₁.bundle 1).card ∧
      -- Round 2: agent 0 is the min-ratio envious agent and envies agent 2.
      I.WwEF1Envies x₁ 0 2 ∧
      ((6 : Fin 7) ∈ x₁.bundle 2) ∧
      -- After transferring good `6` from `2` to `0`, nobody envies `0`.
      let x₂ := transferGood x₁ 0 6
      (∀ a : Fin 3, ¬ I.WwEF1Envies x₂ a 0) ∧
      -- Round 3: agent `2` now wwEF1-envies agent `1` (no other envy exists), so `1` loses a good.
      (∀ a b : Fin 3, I.WwEF1Envies x₂ a b ↔ a = 2 ∧ b = 1) ∧
      ∀ g ∈ x₂.bundle 1, ((transferGood x₂ 2 g).bundle 1).card < (x₁.bundle 1).card := by
  let u : Fin 7 → ℝ := ![1, 10, 10, 3, 3, 3, 2]
  have hu : ∀ j : Fin 7, 0 ≤ u j := fun j => by fin_cases j <;> norm_num [u]
  let η : Fin 3 → ℝ := ![1, 2, 2]
  have hη : ∀ i : Fin 3, 0 < η i := fun i => by fin_cases i <;> norm_num [η]
  let I := WeightedInstance.ofIdentical u hu η hη
  let assign : Fin 7 → Fin 3 := ![0, 1, 2, 2, 2, 2, 2]
  let x₀ := BundleAllocation.ofAssignment assign
  have hx₀0 : x₀.bundle 0 = {0} := by decide
  have hx₀1 : x₀.bundle 1 = {1} := by decide
  have hx₀2 : x₀.bundle 2 = {2, 3, 4, 5, 6} := by decide
  have hx₁0 : (transferGood x₀ 1 2).bundle 0 = {0} := by decide
  have hx₁1 : (transferGood x₀ 1 2).bundle 1 = {1, 2} := by decide
  have hx₁2 : (transferGood x₀ 1 2).bundle 2 = {3, 4, 5, 6} := by decide
  have hx₂0 : (transferGood (transferGood x₀ 1 2) 0 6).bundle 0 = {0, 6} := by decide
  have hx₂1 : (transferGood (transferGood x₀ 1 2) 0 6).bundle 1 = {1, 2} := by decide
  have hx₂2 : (transferGood (transferGood x₀ 1 2) 0 6).bundle 2 = {3, 4, 5} := by decide
  have hsing : ∀ (i : Fin 3) (j : Fin 7), I.singleVal i j = u j := fun i j =>
    WeightedInstance.ofIdentical_singleVal u hu η hη i j
  have hnot : ∀ (x : BundleAllocation 3 7) (a b : Fin 3) (j : Fin 7) (Sa Sb : Finset (Fin 7)),
      x.bundle a = Sa → x.bundle b = Sb → j ∈ Sb →
      (∑ g ∈ Sb, u g) / η b - u j / min (η a) (η b) ≤ (∑ g ∈ Sa, u g) / η a →
      ¬ I.WwEF1Envies x a b := by
    intro x a b j Sa Sb ha hb hj hle ⟨_, hlt⟩
    have h := hlt j (hb ▸ hj)
    rw [ha, hb] at h
    simp only [I, WeightedInstance.ofIdentical_val, WeightedInstance.ofIdentical_η, hsing] at h
    linarith
  refine ⟨I, x₀, WeightedInstance.isIdentical_ofIdentical _ _ _ _,
    WeightedInstance.isAdditive_ofIdentical _ _ _ _,
    BundleAllocation.isComplete_ofAssignment assign, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    match b with
    | 0 => exact hnot x₀ 0 0 0 _ _ hx₀0 hx₀0 (by decide) (by norm_num [u, η])
    | 1 => exact hnot x₀ 0 1 1 _ _ hx₀0 hx₀1 (by decide) (by norm_num [u, η])
    | 2 => exact hnot x₀ 0 2 2 _ _ hx₀0 hx₀2 (by decide) (by norm_num [u, η])
  · refine ⟨⟨2, by rw [hx₀2]; decide⟩, fun j hj => ?_⟩
    rw [hx₀1, hx₀2]; rw [hx₀2] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> simp [I, hsing, u, η] <;> norm_num
  · rw [hx₀2]; decide
  · intro a
    match a with
    | 0 => exact hnot _ 0 1 1 _ _ hx₁0 hx₁1 (by decide) (by norm_num [u, η])
    | 1 => exact hnot _ 1 1 1 _ _ hx₁1 hx₁1 (by decide) (by norm_num [u, η])
    | 2 => exact hnot _ 2 1 1 _ _ hx₁2 hx₁1 (by decide) (by norm_num [u, η])
  · rw [hx₀1, hx₁1]; decide
  · refine ⟨⟨3, by rw [hx₁2]; decide⟩, fun j hj => ?_⟩
    rw [hx₁0, hx₁2]; rw [hx₁2] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> simp [I, hsing, u, η] <;> norm_num
  · rw [hx₁2]; decide
  · intro a
    match a with
    | 0 => exact hnot _ 0 0 0 _ _ hx₂0 hx₂0 (by decide) (by norm_num [u, η])
    | 1 => exact hnot _ 1 0 0 _ _ hx₂1 hx₂0 (by decide) (by norm_num [u, η])
    | 2 => exact hnot _ 2 0 0 _ _ hx₂2 hx₂0 (by decide) (by norm_num [u, η])
  · intro a b
    constructor
    · intro henv
      match a, b with
      | 0, 0 => exact absurd henv (hnot _ 0 0 0 _ _ hx₂0 hx₂0 (by decide) (by norm_num [u, η]))
      | 0, 1 => exact absurd henv (hnot _ 0 1 1 _ _ hx₂0 hx₂1 (by decide) (by norm_num [u, η]))
      | 0, 2 => exact absurd henv (hnot _ 0 2 3 _ _ hx₂0 hx₂2 (by decide) (by norm_num [u, η]))
      | 1, 0 => exact absurd henv (hnot _ 1 0 0 _ _ hx₂1 hx₂0 (by decide) (by norm_num [u, η]))
      | 1, 1 => exact absurd henv (hnot _ 1 1 1 _ _ hx₂1 hx₂1 (by decide) (by norm_num [u, η]))
      | 1, 2 => exact absurd henv (hnot _ 1 2 3 _ _ hx₂1 hx₂2 (by decide) (by norm_num [u, η]))
      | 2, 0 => exact absurd henv (hnot _ 2 0 0 _ _ hx₂2 hx₂0 (by decide) (by norm_num [u, η]))
      | 2, 1 => exact ⟨rfl, rfl⟩
      | 2, 2 => exact absurd henv (hnot _ 2 2 3 _ _ hx₂2 hx₂2 (by decide) (by norm_num [u, η]))
    · rintro ⟨rfl, rfl⟩
      refine ⟨⟨1, by rw [hx₂1]; decide⟩, fun j hj => ?_⟩
      rw [hx₂1, hx₂2]; rw [hx₂1] at hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> simp [I, hsing, u, η] <;> norm_num
  · -- Any good transferred from `1` to `2` in `x₂` reduces `1`'s bundle size below `x₁`.
    intro g hg
    rw [transferGood_bundle_ne _ (by decide : (1 : Fin 3) ≠ 2) g, hx₂1, hx₁1]
    rw [hx₂1] at hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl <;> decide

/-! ### Repaired smallest-good pass-along algorithm & Repaired Lemma 9 -/

/-- Decidable check (charged `m + 2` steps) testing whether agent `a` wwEF1-envies agent `b`
under allocation `x`. -/
private noncomputable def checkWwEF1Envies {n m : ℕ} (I : WeightedInstance n m)
    (x : BundleAllocation n m) (a b : Fin n) : StepM Bool :=
  have := Classical.dec (I.WwEF1Envies x a b)
  StepM.tick (m + 2) (decide (I.WwEF1Envies x a b))

/-- Pick a good `g ∈ S` minimizing `u g` (charged `m + 2` steps). -/
private noncomputable def pickMinGood {m : ℕ} (u : Fin m → ℝ) (S : Finset (Fin m)) :
    StepM (Option (Fin m)) :=
  let stepFn : Option (Fin m) → Fin m → StepM (Option (Fin m)) := fun acc g =>
    if g ∈ S then
      match acc with
      | none => StepM.tick 1 (some g)
      | some g0 =>
        have := Classical.dec (u g < u g0)
        if u g < u g0 then StepM.tick 1 (some g) else StepM.tick 1 (some g0)
    else
      StepM.tick 1 acc
  StepM.foldlM stepFn none (List.finRange m)

private theorem pickMinGood_spec {m : ℕ} (u : Fin m → ℝ) (S : Finset (Fin m)) :
    let res := pickMinGood u S
    res.steps ≤ 2 * m + 1 ∧
    (∀ g, res.val = some g → g ∈ S ∧ ∀ g' ∈ S, u g ≤ u g') ∧
    (S.Nonempty → ∃ g, res.val = some g) := by
  classical
  dsimp only [pickMinGood]
  set stepFn : Option (Fin m) → Fin m → StepM (Option (Fin m)) := fun acc g =>
    if g ∈ S then
      match acc with
      | none => StepM.tick 1 (some g)
      | some g0 => if u g < u g0 then StepM.tick 1 (some g) else StepM.tick 1 (some g0)
    else
      StepM.tick 1 acc
  have hstep_cost : ∀ acc g, (stepFn acc g).steps ≤ 1 := fun acc g => by
    dsimp only [stepFn]
    split_ifs
    · cases acc with
      | none => simp
      | some g0 => dsimp only; split_ifs <;> simp
    · simp
  have hsteps : (StepM.foldlM stepFn none (List.finRange m)).steps ≤ 2 * m + 1 := by
    have h := StepM.foldlM_steps_le stepFn 1 hstep_cost none (List.finRange m)
    simp only [List.length_finRange] at h; omega
  have hind : ∀ (ls : List (Fin m)) (init : Option (Fin m)),
      (∀ g0, init = some g0 → g0 ∈ S) →
      let r := StepM.foldlM stepFn init ls
      (∀ g, r.val = some g → g ∈ S ∧
        (∀ g0, init = some g0 → u g ≤ u g0) ∧
        (∀ g' ∈ ls, g' ∈ S → u g ≤ u g')) ∧
      ((init.isSome ∨ ∃ g' ∈ ls, g' ∈ S) → r.val.isSome) := by
    intro ls
    induction ls with
    | nil =>
      intro init hinit
      simp only [StepM.foldlM_nil, StepM.tick_val, List.not_mem_nil, false_and, exists_false,
        or_false]
      exact ⟨fun g hg => ⟨hinit g hg, fun g0 h0 => by rw [h0] at hg; cases hg; exact le_rfl,
        fun _ h => h.elim⟩, fun h => h⟩
    | cons a rest ih =>
      intro init hinit
      simp only [StepM.foldlM_cons]
      have hmid_mem : ∀ g0, (stepFn init a).val = some g0 → g0 ∈ S := by
        intro g0 hg0; dsimp only [stepFn] at hg0
        by_cases ha : a ∈ S
        · rw [ite_eq_left ha] at hg0
          cases hinit_eq : init with
          | none =>
            rw [hinit_eq] at hg0
            simp only [StepM.tick_val, Option.some.injEq] at hg0; subst hg0; exact ha
          | some g1 =>
            rw [hinit_eq] at hg0; dsimp only at hg0
            split_ifs at hg0 <;> simp only [StepM.tick_val, Option.some.injEq] at hg0 <;> subst hg0
            · exact ha
            · exact hinit g1 hinit_eq
        · rw [ite_eq_right ha] at hg0; exact hinit g0 hg0
      have hmid_le_init : ∀ g0 g1, (stepFn init a).val = some g0 → init = some g1 →
        u g0 ≤ u g1 := by
        intro g0 g1 hg0 h1; dsimp only [stepFn] at hg0
        rw [h1] at hg0
        by_cases ha : a ∈ S
        · rw [ite_eq_left ha] at hg0; dsimp only at hg0
          split_ifs at hg0 with hlt <;>
            simp only [StepM.tick_val, Option.some.injEq] at hg0 <;> subst hg0
          · exact hlt.le
          · exact le_rfl
        · rw [ite_eq_right ha] at hg0
          simp only [StepM.tick_val, Option.some.injEq] at hg0; subst hg0; exact le_rfl
      have hmid_le_a : ∀ g0, (stepFn init a).val = some g0 → a ∈ S → u g0 ≤ u a := by
        intro g0 hg0 ha; dsimp only [stepFn] at hg0
        rw [ite_eq_left ha] at hg0
        cases hinit_eq : init with
        | none =>
          rw [hinit_eq] at hg0
          simp only [StepM.tick_val, Option.some.injEq] at hg0; subst hg0; exact le_rfl
        | some g1 =>
          rw [hinit_eq] at hg0; dsimp only at hg0
          split_ifs at hg0 with hlt <;>
            simp only [StepM.tick_val, Option.some.injEq] at hg0 <;> subst hg0
          · exact le_rfl
          · exact not_lt.mp hlt
      have hmid_some : (init.isSome ∨ a ∈ S) → (stepFn init a).val.isSome := by
        intro h; dsimp only [stepFn]
        by_cases ha : a ∈ S
        · rw [ite_eq_left ha]
          cases init with
          | none => simp
          | some g1 => dsimp only; split_ifs <;> simp
        · rw [ite_eq_right ha]
          rcases h with h1 | h2
          · simpa using h1
          · exact absurd h2 ha
      obtain ⟨hih_val, hih_some⟩ := ih (stepFn init a).val hmid_mem
      refine ⟨fun g hg => ?_, fun h => ?_⟩
      · obtain ⟨hgS, hg_le_mid, hg_le_rest⟩ := hih_val g hg
        refine ⟨hgS, fun g1 h1 => ?_, fun g' hg' hg'S => ?_⟩
        · have hs : (stepFn init a).val.isSome := hmid_some (Or.inl (by simp [h1]))
          obtain ⟨g0, hg0⟩ := Option.isSome_iff_exists.mp hs
          exact (hg_le_mid g0 hg0).trans (hmid_le_init g0 g1 hg0 h1)
        · rcases List.mem_cons.mp hg' with hg'eq | hrest
          · subst hg'eq
            have hs : (stepFn init g').val.isSome := hmid_some (Or.inr hg'S)
            obtain ⟨g0, hg0⟩ := Option.isSome_iff_exists.mp hs
            exact (hg_le_mid g0 hg0).trans (hmid_le_a g0 hg0 hg'S)
          · exact hg_le_rest g' hrest hg'S
      · apply hih_some
        rcases h with hinit_s | ⟨g', hg', hg'S⟩
        · exact Or.inl (hmid_some (Or.inl hinit_s))
        · rcases List.mem_cons.mp hg' with hg'eq | hrest
          · subst hg'eq; exact Or.inl (hmid_some (Or.inr hg'S))
          · exact Or.inr ⟨g', hrest, hg'S⟩
  obtain ⟨hval, hsome⟩ := hind (List.finRange m) none (fun _ h => by cases h)
  refine ⟨hsteps, fun g hg => ?_, fun ⟨g', hg'⟩ => ?_⟩
  · obtain ⟨hgS, _, hle⟩ := hval g hg
    exact ⟨hgS, fun g' hg'S => hle g' (List.mem_finRange g') hg'S⟩
  · exact Option.isSome_iff_exists.mp (hsome (Or.inr ⟨g', List.mem_finRange g', hg'⟩))

/-- Find a wwEF1-envious agent `i` minimizing `v_i(x_i) / η_i`, an agent `h` wwEF1-envied by `i`,
and a minimum-value good `g ∈ x.bundle h`, or return `none` when `x` is already wwEF1. -/
private noncomputable def findEnviousPair {n m : ℕ} (I : WeightedInstance n m)
    (x : BundleAllocation n m) : StepM (Option (Fin n × Fin n × Fin m)) :=
  let innerStep (a : Fin n) (acc : Option (Fin n)) (b : Fin n) : StepM (Option (Fin n)) :=
    match acc with
    | some h0 => StepM.tick 1 (some h0)
    | none =>
      let chk := checkWwEF1Envies I x a b
      ⟨if chk.val then some b else none, chk.steps + 1⟩
  let outerStep (acc : Option (Fin n × Fin n)) (a : Fin n) : StepM (Option (Fin n × Fin n)) :=
    let r := StepM.foldlM (innerStep a) none (List.finRange n)
    match r.val with
    | none => ⟨acc, r.steps + 1⟩
    | some h =>
      match acc with
      | none => ⟨some (a, h), r.steps + 1⟩
      | some (a0, h0) =>
        have := Classical.dec
          (I.val.val a (x.bundle a) / I.η a < I.val.val a0 (x.bundle a0) / I.η a0)
        if I.val.val a (x.bundle a) / I.η a < I.val.val a0 (x.bundle a0) / I.η a0 then
          ⟨some (a, h), r.steps + 2⟩
        else
          ⟨some (a0, h0), r.steps + 2⟩
  let pairRes := StepM.foldlM outerStep none (List.finRange n)
  match pairRes.val with
  | none => ⟨none, pairRes.steps + 1⟩
  | some (i, h) =>
    let gRes := pickMinGood (fun g => I.singleVal i g) (x.bundle h)
    match gRes.val with
    | none => ⟨none, pairRes.steps + gRes.steps + 1⟩
    | some g => ⟨some (i, h, g), pairRes.steps + gRes.steps + 1⟩

private theorem findEnviousPair_spec {n m : ℕ} (I : WeightedInstance n m)
    (x : BundleAllocation n m) :
    let res := findEnviousPair I x
    res.steps ≤ (n + 1) * (n + 1) * (m + 5) + 2 * m + 4 ∧
    (res.val = none → I.IsWwEF1 x) ∧
    (∀ i h g, res.val = some (i, h, g) →
      I.WwEF1Envies x i h ∧
      (∀ c d : Fin n, I.WwEF1Envies x c d →
        I.val.val i (x.bundle i) / I.η i ≤ I.val.val c (x.bundle c) / I.η c) ∧
      g ∈ x.bundle h ∧
      ∀ g' ∈ x.bundle h, I.singleVal i g ≤ I.singleVal i g') := by
  classical
  dsimp only [findEnviousPair]
  set innerStep := fun (a : Fin n) (acc : Option (Fin n)) (b : Fin n) =>
    match acc with
    | some h0 => StepM.tick 1 (some h0)
    | none =>
      let chk := checkWwEF1Envies I x a b
      ⟨if chk.val then some b else none, chk.steps + 1⟩
  have hinner_spec : ∀ (a : Fin n) (ls : List (Fin n)) (init : Option (Fin n)),
      (∀ h0, init = some h0 → I.WwEF1Envies x a h0) →
      let r := StepM.foldlM (innerStep a) init ls
      r.steps ≤ ls.length * (m + 4) + 1 ∧
      (∀ h, r.val = some h → I.WwEF1Envies x a h) ∧
      ((init.isSome ∨ ∃ b ∈ ls, I.WwEF1Envies x a b) → r.val.isSome) := by
    intro a ls
    induction ls with
    | nil =>
      intro init hinit
      simp only [StepM.foldlM_nil, StepM.tick_val, StepM.tick_steps, List.length_nil, zero_mul,
        zero_add, List.not_mem_nil, false_and, exists_false, or_false]
      exact ⟨le_rfl, hinit, fun h => h⟩
    | cons b rest ih =>
      intro init hinit
      simp only [StepM.foldlM_cons]
      have hcost : (innerStep a init b).steps ≤ m + 3 := by
        dsimp only [innerStep]
        cases init with
        | some h0 => simp
        | none => dsimp only [checkWwEF1Envies]; simp
      have hmid_ok : ∀ h, (innerStep a init b).val = some h → I.WwEF1Envies x a h := by
        intro h hh; dsimp only [innerStep] at hh
        cases hinit_eq : init with
        | some h0 =>
          rw [hinit_eq] at hh
          simp only [StepM.tick_val, Option.some.injEq] at hh; subst hh; exact hinit h0 hinit_eq
        | none =>
          rw [hinit_eq] at hh; dsimp only [checkWwEF1Envies] at hh
          simp only [StepM.tick_val, decide_eq_true_eq] at hh
          split_ifs at hh with hdec
          simp only [Option.some.injEq] at hh; subst hh; exact hdec
      have hmid_some : (init.isSome ∨ I.WwEF1Envies x a b) → (innerStep a init b).val.isSome := by
        intro h; dsimp only [innerStep]
        cases hinit_eq : init with
        | some h0 => simp
        | none =>
          rcases h with h1 | h2
          · simp [hinit_eq] at h1
          · dsimp only [checkWwEF1Envies]
            have hdec : decide (I.WwEF1Envies x a b) = true := decide_eq_true h2
            simp [hdec]
      obtain ⟨hih_st, hih_ok, hih_some⟩ := ih (innerStep a init b).val hmid_ok
      refine ⟨?_, hih_ok, fun h => ?_⟩
      · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      · apply hih_some
        rcases h with h1 | ⟨b', hb', henv⟩
        · exact Or.inl (hmid_some (Or.inl h1))
        · rcases List.mem_cons.mp hb' with hb'eq | hrest
          · subst hb'eq; exact Or.inl (hmid_some (Or.inr henv))
          · exact Or.inr ⟨b', hrest, henv⟩
  set outerStep : Option (Fin n × Fin n) → Fin n → StepM (Option (Fin n × Fin n)) :=
    fun acc a =>
    let r := StepM.foldlM (innerStep a) none (List.finRange n)
    match r.val with
    | none => ⟨acc, r.steps + 1⟩
    | some h =>
      match acc with
      | none => ⟨some (a, h), r.steps + 1⟩
      | some (a0, h0) =>
        if I.val.val a (x.bundle a) / I.η a < I.val.val a0 (x.bundle a0) / I.η a0 then
          ⟨some (a, h), r.steps + 2⟩
        else
          ⟨some (a0, h0), r.steps + 2⟩
  have houter_spec : ∀ (ls : List (Fin n)) (init : Option (Fin n × Fin n)),
      (∀ i h, init = some (i, h) → I.WwEF1Envies x i h) →
      let r := StepM.foldlM outerStep init ls
      r.steps ≤ ls.length * (n * (m + 4) + 4) + 1 ∧
      (∀ i h, r.val = some (i, h) →
        I.WwEF1Envies x i h ∧
        (∀ a0 h0, init = some (a0, h0) →
          I.val.val i (x.bundle i) / I.η i ≤ I.val.val a0 (x.bundle a0) / I.η a0) ∧
        (∀ c ∈ ls, ∀ d : Fin n, I.WwEF1Envies x c d →
          I.val.val i (x.bundle i) / I.η i ≤ I.val.val c (x.bundle c) / I.η c)) ∧
      ((init.isSome ∨ ∃ c ∈ ls, ∃ d : Fin n, I.WwEF1Envies x c d) → r.val.isSome) := by
    intro ls
    induction ls with
    | nil =>
      intro init hinit
      simp only [StepM.foldlM_nil, StepM.tick_val, StepM.tick_steps, List.length_nil, zero_mul,
        zero_add, List.not_mem_nil, false_and, exists_false, or_false]
      exact ⟨le_rfl, fun i h hh => ⟨hinit i h hh, fun a0 h0 h0 => by
        rw [h0] at hh; cases hh; exact le_rfl, fun _ h => h.elim⟩, fun h => h⟩
    | cons a rest ih =>
      intro init hinit
      simp only [StepM.foldlM_cons]
      obtain ⟨hin_st, hin_ok, hin_some⟩ :=
        hinner_spec a (List.finRange n) none (fun _ h => by cases h)
      simp only [List.length_finRange] at hin_st
      have hcost : (outerStep init a).steps ≤ n * (m + 4) + 3 := by
        dsimp only [outerStep]
        cases (StepM.foldlM (innerStep a) none (List.finRange n)).val with
        | none => dsimp only; omega
        | some h =>
          cases init with
          | none => dsimp only; omega
          | some p => dsimp only; split_ifs <;> (dsimp only; omega)
      have hmid_ok : ∀ i h, (outerStep init a).val = some (i, h) → I.WwEF1Envies x i h := by
        intro i h hh; dsimp only [outerStep] at hh
        cases hrv : (StepM.foldlM (innerStep a) none (List.finRange n)).val with
        | none => rw [hrv] at hh; exact hinit i h hh
        | some ha =>
          rw [hrv] at hh
          cases hinit_eq : init with
          | none =>
            rw [hinit_eq] at hh; simp only [Option.some.injEq, Prod.mk.injEq] at hh
            obtain ⟨rfl, rfl⟩ := hh; exact hin_ok ha hrv
          | some p =>
            rw [hinit_eq] at hh; rcases p with ⟨a0, h0⟩; dsimp only at hh
            split_ifs at hh <;> simp only [Option.some.injEq, Prod.mk.injEq] at hh
            · obtain ⟨rfl, rfl⟩ := hh; exact hin_ok ha hrv
            · obtain ⟨rfl, rfl⟩ := hh; exact hinit a0 h0 hinit_eq
      have hmid_le_init : ∀ i h a0 h0, (outerStep init a).val = some (i, h) →
          init = some (a0, h0) →
          I.val.val i (x.bundle i) / I.η i ≤ I.val.val a0 (x.bundle a0) / I.η a0 := by
        intro i h a0 h0 hh h0eq; dsimp only [outerStep] at hh
        rw [h0eq] at hh
        cases hrv : (StepM.foldlM (innerStep a) none (List.finRange n)).val with
        | none => rw [hrv] at hh; cases hh; exact le_rfl
        | some ha =>
          rw [hrv] at hh; dsimp only at hh
          split_ifs at hh with hlt <;> simp only [Option.some.injEq, Prod.mk.injEq] at hh
          · obtain ⟨rfl, rfl⟩ := hh; exact hlt.le
          · obtain ⟨rfl, rfl⟩ := hh; exact le_rfl
      have hmid_le_a : ∀ i h d, (outerStep init a).val = some (i, h) → I.WwEF1Envies x a d →
          I.val.val i (x.bundle i) / I.η i ≤ I.val.val a (x.bundle a) / I.η a := by
        intro i h d hh henv; dsimp only [outerStep] at hh
        have hsome_a : (StepM.foldlM (innerStep a) none (List.finRange n)).val.isSome :=
          hin_some (Or.inr ⟨d, List.mem_finRange d, henv⟩)
        obtain ⟨ha, hrv⟩ := Option.isSome_iff_exists.mp hsome_a
        rw [hrv] at hh
        cases hinit_eq : init with
        | none =>
          rw [hinit_eq] at hh; simp only [Option.some.injEq, Prod.mk.injEq] at hh
          obtain ⟨rfl, rfl⟩ := hh; exact le_rfl
        | some p =>
          rw [hinit_eq] at hh; rcases p with ⟨a0, h0⟩; dsimp only at hh
          split_ifs at hh with hlt <;> simp only [Option.some.injEq, Prod.mk.injEq] at hh
          · obtain ⟨rfl, rfl⟩ := hh; exact le_rfl
          · obtain ⟨rfl, rfl⟩ := hh; exact not_lt.mp hlt
      have hmid_some : (init.isSome ∨ ∃ d : Fin n, I.WwEF1Envies x a d) →
          (outerStep init a).val.isSome := by
        intro h; dsimp only [outerStep]
        cases hrv : (StepM.foldlM (innerStep a) none (List.finRange n)).val with
        | none =>
          rcases h with h1 | ⟨d, henv⟩
          · exact h1
          · have hs := hin_some (Or.inr ⟨d, List.mem_finRange d, henv⟩)
            rw [hrv] at hs; simp at hs
        | some ha =>
          cases init with
          | none => simp
          | some p => dsimp only; split_ifs <;> simp
      obtain ⟨hih_st, hih_val, hih_some⟩ := ih (outerStep init a).val hmid_ok
      refine ⟨?_, fun i h hh => ?_, fun h => ?_⟩
      · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      · obtain ⟨henv_ih, hle_mid, hle_rest⟩ := hih_val i h hh
        refine ⟨henv_ih, fun a0 h0 h0eq => ?_, fun c hc d henv => ?_⟩
        · have hs := hmid_some (Or.inl (by simp [h0eq]))
          obtain ⟨⟨im, hm⟩, hmeq⟩ := Option.isSome_iff_exists.mp hs
          exact (hle_mid im hm hmeq).trans (hmid_le_init im hm a0 h0 hmeq h0eq)
        · rcases List.mem_cons.mp hc with rfl | hrest
          · have hs := hmid_some (Or.inr ⟨d, henv⟩)
            obtain ⟨⟨im, hm⟩, hmeq⟩ := Option.isSome_iff_exists.mp hs
            exact (hle_mid im hm hmeq).trans (hmid_le_a im hm d hmeq henv)
          · exact hle_rest c hrest d henv
      · apply hih_some
        rcases h with h1 | ⟨c, hc, d, henv⟩
        · exact Or.inl (hmid_some (Or.inl h1))
        · rcases List.mem_cons.mp hc with rfl | hrest
          · exact Or.inl (hmid_some (Or.inr ⟨d, henv⟩))
          · exact Or.inr ⟨c, hrest, d, henv⟩
  obtain ⟨hout_st, hout_val, hout_some⟩ :=
    houter_spec (List.finRange n) none (fun _ _ h => by cases h)
  simp only [List.length_finRange] at hout_st
  have hst_bound : n * (n * (m + 4) + 4) + 1 + (2 * m + 1) + 1 ≤
      (n + 1) * (n + 1) * (m + 5) + 2 * m + 4 := by
    have h1 : n * (n * (m + 4) + 4) ≤ (n + 1) * (n + 1) * (m + 5) := by
      have : (n + 1) * (n + 1) * (m + 5) =
          n * (n * (m + 4) + 4) + n * n + 2 * n * m + 6 * n + m + 5 := by ring
      omega
    omega
  cases hpv : (StepM.foldlM outerStep none (List.finRange n)).val with
  | none =>
    dsimp only
    refine ⟨by omega, fun _ => ?_, fun _ _ _ h => by cases h⟩
    rw [I.isWwEF1_iff_no_envy]
    intro c d henv
    have hs := hout_some (Or.inr ⟨c, List.mem_finRange c, d, henv⟩)
    rw [hpv] at hs; simp at hs
  | some p =>
    rcases p with ⟨i, h⟩
    dsimp only
    obtain ⟨henv_ih, _, hmin_i⟩ := hout_val i h hpv
    obtain ⟨hg_st, hg_val, hg_ne⟩ := pickMinGood_spec (fun g => I.singleVal i g) (x.bundle h)
    obtain ⟨g, hgeq⟩ := hg_ne henv_ih.1
    rw [hgeq]; dsimp only
    obtain ⟨hg_mem, hg_min⟩ := hg_val g hgeq
    refine ⟨by omega, (fun hnone => by cases hnone), fun i' h' g' hsome => ?_⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hsome
    obtain ⟨rfl, rfl, rfl⟩ := hsome
    exact ⟨henv_ih, fun c d henv => hmin_i c (List.mem_finRange c) d henv, hg_mem, hg_min⟩

/-- Find some agent `ℓ` who wwEF1-envies agent `c` under allocation `x`, if one exists. -/
private noncomputable def findEnvierOf {n m : ℕ} (I : WeightedInstance n m)
    (x : BundleAllocation n m) (c : Fin n) : StepM (Option (Fin n)) :=
  let stepFn (acc : Option (Fin n)) (ℓ : Fin n) : StepM (Option (Fin n)) :=
    match acc with
    | some ℓ0 => StepM.tick 1 (some ℓ0)
    | none =>
      let chk := checkWwEF1Envies I x ℓ c
      ⟨if chk.val then some ℓ else none, chk.steps + 1⟩
  StepM.foldlM stepFn none (List.finRange n)

private theorem findEnvierOf_spec {n m : ℕ} (I : WeightedInstance n m)
    (x : BundleAllocation n m) (c : Fin n) :
    let res := findEnvierOf I x c
    res.steps ≤ n * (m + 4) + 1 ∧
    (res.val = none → ∀ ℓ : Fin n, ¬ I.WwEF1Envies x ℓ c) ∧
    (∀ ℓ, res.val = some ℓ → I.WwEF1Envies x ℓ c) := by
  classical
  dsimp only [findEnvierOf]
  set stepFn := fun (acc : Option (Fin n)) (ℓ : Fin n) =>
    match acc with
    | some ℓ0 => StepM.tick 1 (some ℓ0)
    | none =>
      let chk := checkWwEF1Envies I x ℓ c
      ⟨if chk.val then some ℓ else none, chk.steps + 1⟩
  have hind : ∀ (ls : List (Fin n)) (init : Option (Fin n)),
      (∀ ℓ0, init = some ℓ0 → I.WwEF1Envies x ℓ0 c) →
      let r := StepM.foldlM stepFn init ls
      r.steps ≤ ls.length * (m + 4) + 1 ∧
      (∀ ℓ, r.val = some ℓ → I.WwEF1Envies x ℓ c) ∧
      ((init.isSome ∨ ∃ ℓ ∈ ls, I.WwEF1Envies x ℓ c) → r.val.isSome) := by
    intro ls
    induction ls with
    | nil =>
      intro init hinit
      simp only [StepM.foldlM_nil, StepM.tick_val, StepM.tick_steps, List.length_nil, zero_mul,
        zero_add, List.not_mem_nil, false_and, exists_false, or_false]
      exact ⟨le_rfl, hinit, fun h => h⟩
    | cons a rest ih =>
      intro init hinit
      simp only [StepM.foldlM_cons]
      have hcost : (stepFn init a).steps ≤ m + 3 := by
        dsimp only [stepFn]; cases init with
        | some _ => simp
        | none => dsimp only [checkWwEF1Envies]; simp
      have hmid_ok : ∀ ℓ, (stepFn init a).val = some ℓ → I.WwEF1Envies x ℓ c := by
        intro ℓ hℓ; dsimp only [stepFn] at hℓ
        cases hinit_eq : init with
        | some ℓ0 =>
          rw [hinit_eq] at hℓ
          simp only [StepM.tick_val, Option.some.injEq] at hℓ; subst hℓ; exact hinit ℓ0 hinit_eq
        | none =>
          rw [hinit_eq] at hℓ; dsimp only [checkWwEF1Envies] at hℓ
          simp only [StepM.tick_val, decide_eq_true_eq] at hℓ
          split_ifs at hℓ with hdec
          simp only [Option.some.injEq] at hℓ; subst hℓ; exact hdec
      have hmid_some : (init.isSome ∨ I.WwEF1Envies x a c) → (stepFn init a).val.isSome := by
        intro h; dsimp only [stepFn]
        cases hinit_eq : init with
        | some _ => simp
        | none =>
          rcases h with h1 | h2
          · simp [hinit_eq] at h1
          · dsimp only [checkWwEF1Envies]
            simp [decide_eq_true h2]
      obtain ⟨hih_st, hih_ok, hih_some⟩ := ih (stepFn init a).val hmid_ok
      refine ⟨?_, hih_ok, fun h => ?_⟩
      · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      · apply hih_some
        rcases h with h1 | ⟨ℓ, hℓ, henv⟩
        · exact Or.inl (hmid_some (Or.inl h1))
        · rcases List.mem_cons.mp hℓ with hℓeq | hrest
          · subst hℓeq; exact Or.inl (hmid_some (Or.inr henv))
          · exact Or.inr ⟨ℓ, hrest, henv⟩
  obtain ⟨hst, hok, hsome⟩ := hind (List.finRange n) none (fun _ h => by cases h)
  simp only [List.length_finRange] at hst
  refine ⟨hst, fun hnone ℓ henv => ?_, hok⟩
  have hs := hsome (Or.inr ⟨ℓ, List.mem_finRange ℓ, henv⟩)
  rw [hnone] at hs; simp at hs

/-- Pass good `g` along the wwEF1-envy chain starting from holder `c` until nobody wwEF1-envies
the current holder (or `fuel` expires). -/
noncomputable def passAlong {n m : ℕ} (I : WeightedInstance n m) :
    ℕ → BundleAllocation n m → Fin n → Fin m → StepM (BundleAllocation n m × Fin n)
  | 0, x, c, _ => StepM.tick 1 (x, c)
  | fuel + 1, x, c, g =>
    let r := findEnvierOf I x c
    match r.val with
    | none => ⟨(x, c), r.steps + 1⟩
    | some ℓ =>
      let res := passAlong I fuel (transferGood x ℓ g) ℓ g
      ⟨res.val, r.steps + res.steps + 2⟩

private theorem passAlong_spec {n m : ℕ} {I : WeightedInstance n m}
    (hid : I.IsIdentical) (hadd : I.IsAdditive)
    (x₀ : BundleAllocation n m) {h : Fin n} {g : Fin m} (hg : g ∈ x₀.bundle h)
    {τ : ℝ} (hτ_h : τ < (I.val.val h (x₀.bundle h) - I.singleVal h g) / I.η h) :
    ∀ (fuel : ℕ) (c : Fin n),
      I.val.val c (x₀.bundle c) / I.η c ≤ τ →
      (Finset.univ.filter fun a : Fin n =>
        I.val.val a (x₀.bundle a) / I.η a < I.val.val c (x₀.bundle c) / I.η c).card ≤ fuel →
      let res := passAlong I fuel (transferGood x₀ c g) c g
      res.steps ≤ (fuel + 1) * (n * (m + 4) + 3) ∧
      res.val.1 = transferGood x₀ res.val.2 g ∧
      res.val.2 ≠ h ∧
      I.val.val res.val.2 (x₀.bundle res.val.2) / I.η res.val.2 ≤
        I.val.val c (x₀.bundle c) / I.η c ∧
      (∀ ℓ : Fin n, ¬ I.WwEF1Envies res.val.1 ℓ res.val.2) ∧
      I.nashWelfare (transferGood x₀ c g) ≤ I.nashWelfare res.val.1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro c hcτ hcard
    have hch : c ≠ h := by
      rintro rfl
      have hsub : (I.val.val c (x₀.bundle c) - I.singleVal c g) / I.η c ≤
          I.val.val c (x₀.bundle c) / I.η c := by
        rw [sub_div]
        have hnn : 0 ≤ I.singleVal c g / I.η c := div_nonneg (I.singleVal_nonneg c g) (I.η_pos c).le
        linarith
      linarith
    have hno_env : ∀ ℓ : Fin n, ¬ I.WwEF1Envies (transferGood x₀ c g) ℓ c := by
      intro ℓ henv
      have hℓc : ℓ ≠ c := ne_of_wwEF1Envies henv
      have hgt := henv.2 g (by simp)
      rw [hid ℓ c ((transferGood x₀ c g).bundle c), val_transfer_self hadd hg hch] at hgt
      have hsing : I.singleVal ℓ g = I.singleVal c g := hid ℓ c {g}
      have hdiv : I.singleVal c g / I.η c ≤ I.singleVal ℓ g / min (I.η ℓ) (I.η c) := by
        rw [hsing]
        rcases (I.singleVal_nonneg c g).eq_or_lt with h0 | hpos
        · rw [← h0, zero_div, zero_div]
        · exact div_le_div_of_nonneg_left hpos.le
            (lt_min (I.η_pos ℓ) (I.η_pos c)) (min_le_right _ _)
      have hℓ_lt : I.val.val ℓ ((transferGood x₀ c g).bundle ℓ) / I.η ℓ <
          I.val.val c (x₀.bundle c) / I.η c := by
        rw [add_div] at hgt; linarith
      have hℓh : ℓ ≠ h := by
        intro hℓh_eq; subst ℓ
        have hvh' := val_transfer_donor hid hadd hg hch
        have hsing' : I.singleVal c g = I.singleVal h g := hid c h {g}
        rw [hvh', hsing'] at hℓ_lt
        linarith
      rw [transferGood_bundle_other hg hℓc hℓh] at hℓ_lt
      have hmem : ℓ ∈ Finset.univ.filter fun a : Fin n =>
          I.val.val a (x₀.bundle a) / I.η a < I.val.val c (x₀.bundle c) / I.η c :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hℓ_lt⟩
      have hpos : 0 < (Finset.univ.filter fun a : Fin n =>
          I.val.val a (x₀.bundle a) / I.η a < I.val.val c (x₀.bundle c) / I.η c).card :=
        Finset.card_pos.mpr ⟨ℓ, hmem⟩
      omega
    simp only [passAlong, StepM.tick_val, StepM.tick_steps]
    exact ⟨by omega, trivial, hch, le_rfl, hno_env, le_rfl⟩
  | succ fuel ih =>
    intro c hcτ hcard
    have hch : c ≠ h := by
      rintro rfl
      have hsub : (I.val.val c (x₀.bundle c) - I.singleVal c g) / I.η c ≤
          I.val.val c (x₀.bundle c) / I.η c := by
        rw [sub_div]
        have hnn : 0 ≤ I.singleVal c g / I.η c := div_nonneg (I.singleVal_nonneg c g) (I.η_pos c).le
        linarith
      linarith
    dsimp only [passAlong]
    obtain ⟨hf_st, hf_none, hf_some⟩ := findEnvierOf_spec I (transferGood x₀ c g) c
    cases hfv : (findEnvierOf I (transferGood x₀ c g) c).val with
    | none =>
      dsimp only
      refine ⟨?_, rfl, hch, le_rfl, hf_none hfv, le_rfl⟩
      have : (fuel + 1 + 1) * (n * (m + 4) + 3) =
          (fuel + 1) * (n * (m + 4) + 3) + (n * (m + 4) + 3) := by ring
      omega
    | some ℓ =>
      dsimp only
      have henv := hf_some ℓ hfv
      have hℓc : ℓ ≠ c := ne_of_wwEF1Envies henv
      have hgt := henv.2 g (by simp)
      rw [hid ℓ c ((transferGood x₀ c g).bundle c), val_transfer_self hadd hg hch] at hgt
      have hsing : I.singleVal ℓ g = I.singleVal c g := hid ℓ c {g}
      have hdiv : I.singleVal c g / I.η c ≤ I.singleVal ℓ g / min (I.η ℓ) (I.η c) := by
        rw [hsing]
        rcases (I.singleVal_nonneg c g).eq_or_lt with h0 | hpos
        · rw [← h0, zero_div, zero_div]
        · exact div_le_div_of_nonneg_left hpos.le
            (lt_min (I.η_pos ℓ) (I.η_pos c)) (min_le_right _ _)
      have hℓ_lt_tmp : I.val.val ℓ ((transferGood x₀ c g).bundle ℓ) / I.η ℓ <
          I.val.val c (x₀.bundle c) / I.η c := by
        rw [add_div] at hgt; linarith
      have hℓh : ℓ ≠ h := by
        intro hℓh_eq; subst ℓ
        have hvh' := val_transfer_donor hid hadd hg hch
        have hsing' : I.singleVal c g = I.singleVal h g := hid c h {g}
        rw [hvh', hsing'] at hℓ_lt_tmp
        linarith
      rw [transferGood_bundle_other hg hℓc hℓh] at hℓ_lt_tmp
      have hℓτ : I.val.val ℓ (x₀.bundle ℓ) / I.η ℓ ≤ τ := hℓ_lt_tmp.le.trans hcτ
      have hcard_lt :
          (Finset.univ.filter fun a : Fin n =>
            I.val.val a (x₀.bundle a) / I.η a < I.val.val ℓ (x₀.bundle ℓ) / I.η ℓ).card <
          (Finset.univ.filter fun a : Fin n =>
            I.val.val a (x₀.bundle a) / I.η a < I.val.val c (x₀.bundle c) / I.η c).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hℓ_lt_tmp⟩, by simp⟩
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          exact ha.trans hℓ_lt_tmp
      have hnw_step : I.nashWelfare (transferGood x₀ c g) ≤
          I.nashWelfare (transferGood (transferGood x₀ c g) ℓ g) :=
        nashWelfare_le_transfer_of_wwEF1Envies hid hadd henv (by simp)
      rw [transferGood_transferGood x₀ c ℓ g] at hnw_step ⊢
      obtain ⟨hih_st, hih_eq, hih_ne, hih_le, hih_noenv, hih_nw⟩ :=
        ih ℓ hℓτ (by omega)
      refine ⟨?_, hih_eq, hih_ne, hih_le.trans hℓ_lt_tmp.le, hih_noenv, hnw_step.trans hih_nw⟩
      have : (fuel + 1 + 1) * (n * (m + 4) + 3) =
          (fuel + 1) * (n * (m + 4) + 3) + (n * (m + 4) + 3) := by ring
      omega

/-- Threshold invariant for the repaired smallest-good pass-along loop:
1. Every agent with weighted utility `< τ` does not wwEF1-envy any agent.
2. Every agent `a ∈ P` (having received an extra good) holds a good `g_a ∈ x.bundle a` whose
   removal brings `a`'s weighted utility to at most `τ`. -/
@[expose] def RepairInvariant {n m : ℕ} (I : WeightedInstance n m)
    (x : BundleAllocation n m) (P : Finset (Fin n)) (τ : ℝ) : Prop :=
  (∀ a b : Fin n, I.val.val a (x.bundle a) / I.η a < τ → ¬ I.WwEF1Envies x a b) ∧
  (∀ a ∈ P, ∃ ga ∈ x.bundle a, (I.val.val a (x.bundle a) - I.singleVal a ga) / I.η a ≤ τ)

/-- **Repaired Lemma 9** (single-round invariant and no-loss guarantee): under
`RepairInvariant I x P τ`, performing one smallest-good pass-along round from a minimum-ratio
envious agent `i` and envied agent `h` gives a recipient `k` and new allocation
`x' = transferGood x k g` such that:
* `h ∉ P` (so no agent in `P` loses a good: `∀ a ∈ P, (x.bundle a).card ≤ (x'.bundle a).card`),
* `RepairInvariant I x' (insert k P) (I.val.val i (x.bundle i) / I.η i)` holds with `τ ≤ τ'`,
* the total number of goods held outside `P` strictly decreases, and
* weighted Nash welfare does not decrease. -/
theorem repaired_extra_good_no_loss {n m : ℕ} {I : WeightedInstance n m}
    (hid : I.IsIdentical) (hadd : I.IsAdditive)
    {x : BundleAllocation n m} {P : Finset (Fin n)} {τ : ℝ}
    (hinv : RepairInvariant I x P τ)
    {i h : Fin n} {g : Fin m}
    (henv : I.WwEF1Envies x i h)
    (hmin_i : ∀ c d : Fin n, I.WwEF1Envies x c d →
      I.val.val i (x.bundle i) / I.η i ≤ I.val.val c (x.bundle c) / I.η c)
    (hg : g ∈ x.bundle h)
    (hg_min : ∀ g' ∈ x.bundle h, I.singleVal i g ≤ I.singleVal i g') :
    let τ' := I.val.val i (x.bundle i) / I.η i
    let res := passAlong I n (transferGood x i g) i g
    let x' := res.val.1
    let k := res.val.2
    h ∉ P ∧
    τ ≤ τ' ∧
    (∀ a ∈ P, (x.bundle a).card ≤ (x'.bundle a).card) ∧
    RepairInvariant I x' (insert k P) τ' ∧
    (∑ a ∈ Finset.univ \ insert k P, (x'.bundle a).card) <
      (∑ a ∈ Finset.univ \ P, (x.bundle a).card) ∧
    I.nashWelfare x ≤ I.nashWelfare x' ∧
    (x.IsComplete → x'.IsComplete) ∧
    res.steps ≤ (n + 1) * (n * (m + 4) + 3) := by
  intro τ' res x' k
  have hτ_le : τ ≤ τ' := by
    by_contra hlt; push Not at hlt
    exact hinv.1 i h hlt henv
  have hh_notP : h ∉ P := by
    intro hhP
    obtain ⟨gh, hgh, hgh_le⟩ := hinv.2 h hhP
    have hgt := val_erase_div_gt_of_wwEF1Envies hid henv hgh
    have hsing : I.singleVal i gh = I.singleVal h gh := hid i h {gh}
    rw [hsing] at hgt
    linarith
  have hτ'_h : τ' < (I.val.val h (x.bundle h) - I.singleVal h g) / I.η h := by
    have hgt := val_erase_div_gt_of_wwEF1Envies hid henv hg
    have hsing : I.singleVal i g = I.singleVal h g := hid i h {g}
    rwa [hsing] at hgt
  have hcard_le_n : (Finset.univ.filter fun a : Fin n =>
      I.val.val a (x.bundle a) / I.η a < I.val.val i (x.bundle i) / I.η i).card ≤ n := by
    have h1 := Finset.card_filter_le (Finset.univ : Finset (Fin n))
      (fun a : Fin n => I.val.val a (x.bundle a) / I.η a < I.val.val i (x.bundle i) / I.η i)
    simpa using h1
  obtain ⟨hp_st, hp_eq, hp_ne, hp_le, hp_noenv, hp_nw⟩ :=
    passAlong_spec hid hadd x hg hτ'_h n i le_rfl hcard_le_n
  have hnw_init : I.nashWelfare x ≤ I.nashWelfare (transferGood x i g) :=
    nashWelfare_le_transfer_of_wwEF1Envies hid hadd henv hg
  -- No agent in `P` loses any good (`h ∉ P`).
  have hno_loss : ∀ a ∈ P, (x.bundle a).card ≤ (x'.bundle a).card := by
    intro a haP
    have hah : a ≠ h := fun h => hh_notP (h ▸ haP)
    change (x.bundle a).card ≤ (res.val.1.bundle a).card
    rw [hp_eq]
    by_cases hak : a = k
    · subst hak
      rw [transferGood_bundle_self]
      exact Finset.card_le_card (Finset.subset_insert g _)
    · rw [transferGood_bundle_other hg hak hah]
  -- Check `RepairInvariant I x' (insert k P) τ'`.
  have hinv' : RepairInvariant I x' (insert k P) τ' := by
    constructor
    · -- (I1): any `a` with `v(x'_a) / η_a < τ'` envies nobody in `x'`.
      intro a b ha_lt henv'
      have hah : a ≠ h := by
        intro hah_eq; subst a
        have hvh' : I.val.val h (x'.bundle h) = I.val.val h (x.bundle h) - I.singleVal h g := by
          change I.val.val h (res.val.1.bundle h) = _
          rw [hp_eq, val_transfer_donor hid hadd hg hp_ne, hid.singleVal _ h g]
        rw [hvh'] at ha_lt
        linarith
      have ha_le : I.val.val a (x.bundle a) / I.η a ≤ I.val.val a (x'.bundle a) / I.η a := by
        apply div_le_div_of_nonneg_right _ (I.η_pos a).le
        change I.val.val a (x.bundle a) ≤ I.val.val a (res.val.1.bundle a)
        rw [hp_eq]
        by_cases hak : a = k
        · rw [hak, transferGood_bundle_self]
          exact I.val.mono k (Finset.subset_insert g _)
        · rw [transferGood_bundle_other hg hak hah]
      have ha_old_lt : I.val.val a (x.bundle a) / I.η a < τ' := lt_of_le_of_lt ha_le ha_lt
      -- Therefore `a` did not wwEF1-envy any agent in `x`.
      have hno_old : ∀ d : Fin n, ¬ I.WwEF1Envies x a d := fun d h =>
        not_le_of_gt ha_old_lt (hmin_i a d h)
      by_cases hbk : b = k
      · subst hbk; exact hp_noenv a henv'
      · by_cases hbh : b = h
        · subst b
          -- Since `a` did not envy `h` in `x`, some `g* ∈ x.bundle h` witnessed non-envy.
          -- Because `|(x.bundle h)| ≥ 2` and `g` minimized `u` on `x.bundle h`,
          -- some `g' ∈ x.bundle h \ {g}` satisfies `u g' ≥ u g*`, so `a` does not envy `h`.
          have hno_h := hno_old h
          have hne_h : (x.bundle h).Nonempty := ⟨g, hg⟩
          have hex_gs : ∃ gs ∈ x.bundle h,
              I.val.val a (x.bundle h) / I.η h - I.singleVal a gs / min (I.η a) (I.η h) ≤
                I.val.val a (x.bundle a) / I.η a := by
            by_contra hall; push Not at hall
            exact hno_h ⟨hne_h, hall⟩
          obtain ⟨gs, hgs, hgs_le⟩ := hex_gs
          have hcard2 := card_ge_two_of_wwEF1Envies hid hadd henv
          have hne_erase : ((x.bundle h).erase g).Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem hg]; omega
          have hex_g' : ∃ g' ∈ (x.bundle h).erase g, I.singleVal a gs ≤ I.singleVal a g' := by
            by_cases hgsg : gs = g
            · subst gs
              obtain ⟨g', hg'⟩ := hne_erase
              refine ⟨g', hg', ?_⟩
              rw [hid.singleVal a i g, hid.singleVal a i g']
              exact hg_min g' (Finset.mem_of_mem_erase hg')
            · exact ⟨gs, Finset.mem_erase.mpr ⟨hgsg, hgs⟩, le_rfl⟩
          obtain ⟨g', hg', hg'_ge⟩ := hex_g'
          have hg'_in : g' ∈ x'.bundle h := by
            change g' ∈ res.val.1.bundle h
            rw [hp_eq, transferGood_bundle_ne x hp_ne.symm g]; exact hg'
          have hlt' := henv'.2 g' hg'_in
          have hvh_le : I.val.val a (x'.bundle h) ≤ I.val.val a (x.bundle h) := by
            change I.val.val a (res.val.1.bundle h) ≤ _
            rw [hp_eq, transferGood_bundle_ne x hp_ne.symm g]
            exact I.val.mono a (Finset.erase_subset g _)
          have hdiv1 : I.val.val a (x'.bundle h) / I.η h ≤ I.val.val a (x.bundle h) / I.η h :=
            div_le_div_of_nonneg_right hvh_le (I.η_pos h).le
          have hdiv2 : I.singleVal a gs / min (I.η a) (I.η h) ≤
              I.singleVal a g' / min (I.η a) (I.η h) :=
            div_le_div_of_nonneg_right hg'_ge (lt_min (I.η_pos a) (I.η_pos h)).le
          linarith
        · -- `b ≠ k` and `b ≠ h`: `x'.bundle b = x.bundle b`.
          have hb_eq : x'.bundle b = x.bundle b := by
            change res.val.1.bundle b = _
            rw [hp_eq, transferGood_bundle_other hg hbk hbh]
          apply hno_old b
          refine ⟨hb_eq ▸ henv'.1, fun j hj => ?_⟩
          have hj' : j ∈ x'.bundle b := hb_eq.symm ▸ hj
          have hlt' := henv'.2 j hj'
          rw [hb_eq] at hlt'
          linarith
    · -- (I2): every `a ∈ insert k P` has `ga ∈ x'.bundle a` with `(v(x'_a) - u_{ga}) / η_a ≤ τ'`.
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | haP
      · refine ⟨g, by
          change g ∈ res.val.1.bundle k
          rw [hp_eq, transferGood_bundle_self]
          exact Finset.mem_insert_self _ _, ?_⟩
        have hvk' : I.val.val k (x'.bundle k) = I.val.val k (x.bundle k) + I.singleVal k g := by
          change I.val.val k (res.val.1.bundle k) = _
          rw [hp_eq, val_transfer_self hadd hg hp_ne]
        rw [hvk', add_sub_cancel_right]
        exact hp_le
      · by_cases hak : a = k
        · rw [hak]
          refine ⟨g, by
            change g ∈ res.val.1.bundle k
            rw [hp_eq, transferGood_bundle_self]
            exact Finset.mem_insert_self _ _, ?_⟩
          have hvk' : I.val.val k (x'.bundle k) = I.val.val k (x.bundle k) + I.singleVal k g := by
            change I.val.val k (res.val.1.bundle k) = _
            rw [hp_eq, val_transfer_self hadd hg hp_ne]
          rw [hvk', add_sub_cancel_right]
          exact hp_le
        · have hah : a ≠ h := fun h => hh_notP (h ▸ haP)
          have ha_eq : x'.bundle a = x.bundle a := by
            change res.val.1.bundle a = _
            rw [hp_eq, transferGood_bundle_other hg hak hah]
          obtain ⟨ga, hga, hga_le⟩ := hinv.2 a haP
          exact ⟨ga, ha_eq.symm ▸ hga, by rw [ha_eq]; exact hga_le.trans hτ_le⟩
  -- Strictly decreasing measure: goods held outside `P`.
  have hdrop : (∑ a ∈ Finset.univ \ insert k P, (x'.bundle a).card) <
      ∑ a ∈ Finset.univ \ P, (x.bundle a).card := by
    have hsub : Finset.univ \ insert k P ⊆ Finset.univ \ P :=
      Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.subset_insert k P)
    have hh_mem : h ∈ Finset.univ \ insert k P := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
      exact ⟨hp_ne.symm, hh_notP⟩
    have hsum_le : ∑ a ∈ Finset.univ \ insert k P, (x'.bundle a).card <
        ∑ a ∈ Finset.univ \ insert k P, (x.bundle a).card := by
      refine Finset.sum_lt_sum (fun a ha => ?_) ⟨h, hh_mem, ?_⟩
      · have hak : a ≠ k := fun h => by simp [h] at ha
        change (res.val.1.bundle a).card ≤ (x.bundle a).card
        rw [hp_eq, transferGood_bundle_ne x hak g]
        exact Finset.card_le_card (Finset.erase_subset g _)
      · change (res.val.1.bundle h).card < (x.bundle h).card
        rw [hp_eq, transferGood_bundle_ne x hp_ne.symm g]
        exact Finset.card_erase_lt_of_mem hg
    exact lt_of_lt_of_le hsum_le (Finset.sum_le_sum_of_subset hsub)
  refine ⟨hh_notP, hτ_le, hno_loss, hinv', hdrop, hnw_init.trans hp_nw, fun hx => ?_, hp_st⟩
  change res.val.1.IsComplete
  rw [hp_eq]
  exact isComplete_transferGood hx k g

/-- Fuel-bounded outer repair loop performing smallest-good pass-along rounds. -/
private noncomputable def wwEF1RepairAux {n m : ℕ} (I : WeightedInstance n m) :
    ℕ → BundleAllocation n m → StepM (BundleAllocation n m)
  | 0, x => StepM.tick 1 x
  | fuel + 1, x =>
    let fRes := findEnviousPair I x
    match fRes.val with
    | none => ⟨x, fRes.steps + 1⟩
    | some (i, _, g) =>
      let pRes := passAlong I n (transferGood x i g) i g
      let recRes := wwEF1RepairAux I fuel pRes.val.1
      ⟨recRes.val, fRes.steps + pRes.steps + recRes.steps + 2⟩

/-- **Repaired wwEF1 post-processing algorithm** (Section 3.4, `main.tex:427-454`): starting from
any allocation `x`, runs at most `m` smallest-good pass-along rounds (`≤ n * m` transfers) to
produce a wwEF1 allocation without decreasing weighted Nash welfare. -/
noncomputable def wwEF1Repair {n m : ℕ} (I : WeightedInstance n m)
    (x : BundleAllocation n m) : StepM (BundleAllocation n m) :=
  wwEF1RepairAux I m x

/-- Correctness and polynomial step bound for `wwEF1Repair`. -/
theorem wwEF1Repair_spec {n m : ℕ} {I : WeightedInstance n m}
    (hid : I.IsIdentical) (hadd : I.IsAdditive) (x : BundleAllocation n m) :
    let res := wwEF1Repair I x
    (x.IsComplete → res.val.IsComplete) ∧
    I.IsWwEF1 res.val ∧
    I.nashWelfare x ≤ I.nashWelfare res.val ∧
    res.steps ≤
      (m + 1) * ((n + 1) * (n + 1) * (m + 5) + (n + 1) * (n * (m + 4) + 3) + 2 * m + 6) := by
  have hind : ∀ (fuel : ℕ) (x : BundleAllocation n m) (P : Finset (Fin n)) (τ : ℝ),
      RepairInvariant I x P τ →
      (∑ a ∈ Finset.univ \ P, (x.bundle a).card) ≤ fuel →
      let res := wwEF1RepairAux I fuel x
      (x.IsComplete → res.val.IsComplete) ∧
      I.IsWwEF1 res.val ∧
      I.nashWelfare x ≤ I.nashWelfare res.val ∧
      res.steps ≤
        (fuel + 1) * ((n + 1) * (n + 1) * (m + 5) + (n + 1) * (n * (m + 4) + 3) + 2 * m + 6) := by
    intro fuel
    induction fuel with
    | zero =>
      intro x P τ hinv hsum0
      simp only [wwEF1RepairAux, StepM.tick_val, StepM.tick_steps]
      have hww : I.IsWwEF1 x := by
        rw [I.isWwEF1_iff_no_envy]
        intro c d henv
        have hc_ge : τ ≤ I.val.val c (x.bundle c) / I.η c := by
          by_contra hlt; push Not at hlt; exact hinv.1 c d hlt henv
        have hd_notP : d ∉ P := by
          intro hdP
          obtain ⟨gd, hgd, hgd_le⟩ := hinv.2 d hdP
          have hgt := val_erase_div_gt_of_wwEF1Envies hid henv hgd
          rw [hid.singleVal c d gd] at hgt
          linarith
        have hd_mem : d ∈ Finset.univ \ P :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ d, hd_notP⟩
        have hcard_le : (x.bundle d).card ≤ ∑ a ∈ Finset.univ \ P, (x.bundle a).card :=
          Finset.single_le_sum (f := fun a => (x.bundle a).card) (fun _ _ => Nat.zero_le _) hd_mem
        have hpos : 0 < (x.bundle d).card := Finset.card_pos.mpr henv.1
        omega
      refine ⟨id, hww, le_rfl, ?_⟩
      have : 1 ≤ (n + 1) * (n + 1) * (m + 5) + (n + 1) * (n * (m + 4) + 3) + 2 * m + 6 := by omega
      omega
    | succ fuel ih =>
      intro x P τ hinv hsum
      dsimp only [wwEF1RepairAux]
      obtain ⟨hf_st, hf_none, hf_some⟩ := findEnviousPair_spec I x
      cases hfv : (findEnviousPair I x).val with
      | none =>
        dsimp only
        refine ⟨id, hf_none hfv, le_rfl, ?_⟩
        set B := (n + 1) * (n + 1) * (m + 5) + (n + 1) * (n * (m + 4) + 3) + 2 * m + 6
        have h1 : (findEnviousPair I x).steps + 1 ≤ B := by omega
        exact h1.trans (Nat.le_mul_of_pos_left B (Nat.succ_pos _))
      | some t =>
        rcases t with ⟨i, h, g⟩
        dsimp only
        obtain ⟨henv, hmin_i, hg, hg_min⟩ := hf_some i h g hfv
        obtain ⟨_, _, _, hinv', hdrop, hnw1, hcomp1, hp_st⟩ :=
          repaired_extra_good_no_loss hid hadd hinv henv hmin_i hg hg_min
        obtain ⟨hih_comp, hih_ww, hih_nw, hih_st⟩ :=
          ih (passAlong I n (transferGood x i g) i g).val.1
            (insert (passAlong I n (transferGood x i g) i g).val.2 P)
            (I.val.val i (x.bundle i) / I.η i) hinv' (by omega)
        refine ⟨fun hx => hih_comp (hcomp1 hx), hih_ww, hnw1.trans hih_nw, ?_⟩
        set B := (n + 1) * (n + 1) * (m + 5) + (n + 1) * (n * (m + 4) + 3) + 2 * m + 6
        have hmul : (fuel + 1 + 1) * B = (fuel + 1) * B + B := by ring
        omega
  -- Initial invariant at `P = ∅`, `τ = 0`: `∑ a ∈ univ, |(x.bundle a)| ≤ m`.
  have hinit_inv : RepairInvariant I x ∅ 0 := by
    refine ⟨fun a _ ha_lt => ?_, fun _ h => absurd h (Finset.notMem_empty _)⟩
    have hnn : 0 ≤ I.val.val a (x.bundle a) / I.η a :=
      div_nonneg (I.val_nonneg a _) (I.η_pos a).le
    linarith
  have hinit_sum : (∑ a ∈ Finset.univ \ (∅ : Finset (Fin n)), (x.bundle a).card) ≤ m := by
    rw [Finset.sdiff_empty]
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n))) x.bundle :=
      fun a _ b _ hab =>
      x.pairwiseDisjoint hab
    rw [← Finset.card_biUnion hdisj]
    exact (Finset.card_le_univ _).trans (by simp)
  exact hind m x ∅ 0 hinit_inv hinit_sum

/-! ### Theorem 4 (`thm:ptasfair`, `main.tex:389-391`) -/

/-- **Algorithm for Theorem 4** (`thm:ptasfair`, `main.tex:389-393`): run the PTAS `ptasSolve`
and then apply `wwEF1Repair` to obtain a complete `(1 - ε)`-approximate MNW and wwEF1 allocation. -/
noncomputable def ptasFairSolve {n m : ℕ} (I : WeightedInstance n m) (hn : 0 < n) (ε : ℝ) :
    StepM (BundleAllocation n m) :=
  let ptasRes := ptasSolve I hn ε
  let repRes := wwEF1Repair I ptasRes.val
  ⟨repRes.val, ptasRes.steps + repRes.steps + 1⟩

/-- **Theorem 4** (`thm:ptasfair`, `main.tex:389-391`): For asymmetric agents with identical,
additive valuations and any `ε ∈ (0, 1)`, `ptasFairSolve` computes a complete allocation that is
both `(1 - ε)`-approximately Nash-optimal and wwEF1 in `poly(n, (m + 1)^(O(1 / ε^2)))` Real-RAM
operations. -/
theorem theorem_ptas_fair {n m : ℕ} (I : WeightedInstance n m) (hn : 0 < n)
    (hid : I.IsIdentical) (hadd : I.IsAdditive) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let res := ptasFairSolve I hn ε
    let s := ptasPrecisionExp ε
    I.IsApproxMNW (1 - ε) res.val ∧
    I.IsWwEF1 res.val ∧
    2 ^ s ≤ max 16 (2 * ⌈(16 - 8 * ε) / ε⌉₊) ∧
    res.steps ≤
      (n + 1) * (n + 3) +
      (6 * (2 ^ s * 2 ^ s + 1) + 6) * (m + 1) ^ (2 ^ s * 2 ^ s + 2) +
      (n + 1) * ((2 ^ s * 2 ^ s + 7) * (m + 1) ^ (2 * (2 ^ s * 2 ^ s)) + 8) +
      n * ((configDim (2 ^ s) + 6) * (m + 3) + 5) + 3 * m + n + 7 +
      (m + 1) * ((n + 1) * (n + 1) * (m + 5) + (n + 1) * (n * (m + 4) + 3) + 2 * m + 6) := by
  intro res s
  obtain ⟨⟨hptas_comp, hptas_approx⟩, hpow_bound, hptas_steps⟩ :=
    theorem_ptas I hn hid hadd hε0 hε1
  obtain ⟨hrep_comp, hrep_ww, hrep_nw, hrep_steps⟩ :=
    wwEF1Repair_spec hid hadd (ptasSolve I hn ε).val
  refine ⟨⟨hrep_comp hptas_comp, fun y hy => (hptas_approx y hy).trans hrep_nw⟩,
    hrep_ww, hpow_bound, ?_⟩
  change (ptasSolve I hn ε).steps + (wwEF1Repair I (ptasSolve I hn ε).val).steps + 1 ≤ _
  dsimp only [s]
  omega

end Papers.arxiv_2112_10199
