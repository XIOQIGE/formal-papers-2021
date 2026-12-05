module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neta Dafni, Yuval Filmus, Noam Lifshitz,
   Nathan Lindzey, and Marc Vinyals, "Complexity Measures on the Symmetric Group and Beyond",
   lipics-itcs-2021-87, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2021.87. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import Papers.lipics_itcs_2021_87.Defs

import CslibFrontier.Computability.QueryComplexity.NisanSzegedy
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classical Complexity Measure Relations on `S_n`

This file proves the classical polynomial relations among the complexity measures on
`S_n = Equiv.Perm (Fin n)`:

* `s(f) ≤ bs(f) ≤ fbs(f) ≤ C(f) ≤ UC(f) ≤ D(f)` and `adeg_ε(f) ≤ deg(f) ≤ UC(f) ≤ D(f)`;
* Cube embedding and Nisan–Szegedy bounds: `(1 - 2ε) bs(f) ≤ 2 adeg_ε(f)²`,
  `bs(f) ≤ 2 deg(f)²`, and `bs(f) ≤ 6 adeg_{1/3}(f)²`;
* Minimal sensitive block size bound `|B| ≤ 3 s(f)` and Nisan's certificate bound
  `C(f) ≤ 3 s(f) bs(f) ≤ 3 bs(f)²`;
* Beals–Buhrman–Cleve–Mosca–de Wolf decision tree bound on `S_n`:
  `D(f) ≤ 2 bs_0(f) C_1(f) ≤ 2 bs(f) C(f) ≤ 6 bs(f)³`.
-/

public section

namespace Papers.lipics_itcs_2021_87

open Finset

/-! ## Elementary chain: `s ≤ bs ≤ fbs ≤ C ≤ UC ≤ D` and `adeg ≤ deg ≤ UC` -/

/-- Every sensitive transposition is a sensitive block. -/
theorem isPermSensitiveBlock_of_swap {n : ℕ} {f : Equiv.Perm (Fin n) → Bool}
    {π : Equiv.Perm (Fin n)} {e : Finset (Fin n)} (he : IsPermSensitiveSwap f π e) :
    IsPermSensitiveBlock f π e := by
  obtain ⟨a, b, -, rfl, hne⟩ := he
  refine ⟨π * Equiv.swap a b, fun i hi ↦ ?_, hne⟩
  have hia : i ≠ a := fun h ↦ hi (by simp [h])
  have hib : i ≠ b := fun h ↦ hi (by simp [h])
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hia hib]

/-- Sensitivity is at most block sensitivity at every input: `s(f, π) ≤ bs(f, π)`. -/
theorem permSensitivityAt_le_permBlockSensitivityAt {n : ℕ} (f : Equiv.Perm (Fin n) → Bool)
    (π : Equiv.Perm (Fin n)) :
    permSensitivityAt f π ≤ permBlockSensitivityAt f π := by
  classical
  refine Finset.sup_le fun F hF ↦ ?_
  have hF' : F ∈ permSensitiveBlockFamilies f π := by
    rw [mem_permSensitiveSwapFamilies] at hF
    rw [mem_permSensitiveBlockFamilies]
    exact ⟨fun e he ↦ isPermSensitiveBlock_of_swap (hF.1 e he), hF.2⟩
  exact Finset.le_sup (f := Finset.card) hF'

/-- Sensitivity is at most block sensitivity: `s(f) ≤ bs(f)`. -/
theorem permSensitivity_le_permBlockSensitivity {n : ℕ} (f : Equiv.Perm (Fin n) → Bool) :
    permSensitivity f ≤ permBlockSensitivity f :=
  Finset.sup_le fun π _ ↦
    (permSensitivityAt_le_permBlockSensitivityAt f π).trans (Finset.le_sup (mem_univ π))

/-- Every sensitive block meets every certificate at `π`. -/
theorem exists_mem_inter_of_isPermCertificate {n : ℕ} {f : Equiv.Perm (Fin n) → Bool}
    {π : Equiv.Perm (Fin n)} {S B : Finset (Fin n)}
    (hS : IsPermCertificate f π S) (hB : IsPermSensitiveBlock f π B) :
    ∃ i ∈ S, i ∈ B := by
  by_contra h
  push Not at h
  obtain ⟨σ, hσ, hne⟩ := hB
  exact hne (hS σ fun i hi ↦ hσ i (h i hi))

/-- Any fractional block weight at `π` has total weight bounded above by any certificate size. -/
theorem sum_le_card_of_isPermFractionalBlockWeight {n : ℕ} {f : Equiv.Perm (Fin n) → Bool}
    {π : Equiv.Perm (Fin n)} {w : Finset (Fin n) → ℝ} {S : Finset (Fin n)}
    (hw : IsPermFractionalBlockWeight f π w) (hS : IsPermCertificate f π S) :
    ∑ B : Finset (Fin n), w B ≤ (S.card : ℝ) := by
  classical
  have hle1 : ∑ B : Finset (Fin n), w B ≤
      ∑ B : Finset (Fin n), ∑ i ∈ S, if i ∈ B then w B else 0 := by
    refine Finset.sum_le_sum fun B _ ↦ ?_
    by_cases hB : IsPermSensitiveBlock f π B
    · obtain ⟨i₀, hi₀S, hi₀B⟩ := exists_mem_inter_of_isPermCertificate hS hB
      calc w B = (fun i ↦ if i ∈ B then w B else 0) i₀ := by simp [hi₀B]
        _ ≤ ∑ i ∈ S, (fun i ↦ if i ∈ B then w B else 0) i :=
          Finset.single_le_sum (f := fun i ↦ if i ∈ B then w B else 0)
            (fun i _ ↦ by split_ifs <;> linarith [hw.1 B]) hi₀S
    · rw [hw.2.1 B hB]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      split_ifs <;> linarith [hw.1 B]
  have hswap : ∑ B : Finset (Fin n), ∑ i ∈ S, (if i ∈ B then w B else 0) =
      ∑ i ∈ S, ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) ↦ i ∈ B), w B := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_filter]
  have hle2 : ∑ i ∈ S, ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) ↦ i ∈ B), w B ≤
      (S.card : ℝ) := by
    calc ∑ i ∈ S, ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) ↦ i ∈ B), w B
        ≤ ∑ _i ∈ S, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hw.2.2 i
      _ = (S.card : ℝ) := by simp
  linarith

/-- Fractional block sensitivity at `π` is at least block sensitivity at `π`. -/
theorem permBlockSensitivityAt_le_permFractionalBlockSensitivityAt {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) (π : Equiv.Perm (Fin n)) :
    (permBlockSensitivityAt f π : ℝ) ≤ permFractionalBlockSensitivityAt f π := by
  classical
  have hne : (permSensitiveBlockFamilies f π).Nonempty :=
    ⟨∅, mem_permSensitiveBlockFamilies.mpr (by simp)⟩
  obtain ⟨F, hF, hFcard⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [permBlockSensitivityAt_eq_sup, hFcard]
  rw [mem_permSensitiveBlockFamilies] at hF
  let w : Finset (Fin n) → ℝ := fun B ↦ if B ∈ F then 1 else 0
  have hw : IsPermFractionalBlockWeight f π w := by
    refine ⟨fun B ↦ by simp only [w]; split_ifs <;> norm_num, ?_, ?_⟩
    · intro B hB
      have hnot : B ∉ F := fun h ↦ hB (hF.1 B h)
      simp [w, hnot]
    · intro i
      have hcard_le : (F.filter fun B ↦ i ∈ B).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro B₁ hB₁ B₂ hB₂
        by_contra hneB
        have h1 := mem_filter.mp hB₁
        have h2 := mem_filter.mp hB₂
        exact Finset.disjoint_left.mp (hF.2 h1.1 h2.1 hneB) h1.2 h2.2
      have hset : (Finset.univ.filter (fun B : Finset (Fin n) ↦ i ∈ B)).filter (fun B ↦ B ∈ F) =
          F.filter fun B ↦ i ∈ B := by
        ext B
        simp [and_comm]
      have hsum : ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) ↦ i ∈ B), w B =
          ((F.filter fun B ↦ i ∈ B).card : ℝ) := by
        simp only [w, Finset.sum_boole, hset]
      rw [hsum]
      exact_mod_cast hcard_le
  have hsumF : ∑ B : Finset (Fin n), w B = (F.card : ℝ) := by simp [w]
  have hbdd : BddAbove {v : ℝ | ∃ w' : Finset (Fin n) → ℝ,
      IsPermFractionalBlockWeight f π w' ∧ v = ∑ B : Finset (Fin n), w' B} := by
    refine ⟨(n : ℝ), ?_⟩
    rintro v ⟨w', hw', rfl⟩
    simpa using sum_le_card_of_isPermFractionalBlockWeight hw' (isPermCertificate_univ f π)
  exact le_csSup hbdd ⟨w, hw, hsumF.symm⟩

/-- Block sensitivity is at most fractional block sensitivity: `bs(f) ≤ fbs(f)`. -/
theorem permBlockSensitivity_le_permFractionalBlockSensitivity {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) :
    (permBlockSensitivity f : ℝ) ≤ permFractionalBlockSensitivity f := by
  obtain ⟨π, -, hπ⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (permBlockSensitivityAt f)
  rw [permBlockSensitivity, hπ]
  exact (permBlockSensitivityAt_le_permFractionalBlockSensitivityAt f π).trans
    (Finset.le_sup' (permFractionalBlockSensitivityAt f) (mem_univ π))

/-- Fractional block sensitivity at `π` is at most certificate complexity at `π`. -/
theorem permFractionalBlockSensitivityAt_le_permCertificateComplexityAt {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) (π : Equiv.Perm (Fin n)) :
    permFractionalBlockSensitivityAt f π ≤ (permCertificateComplexityAt f π : ℝ) := by
  obtain ⟨S, hS, hScard⟩ := exists_isPermCertificate_at f π
  have hne : {v : ℝ | ∃ w : Finset (Fin n) → ℝ,
      IsPermFractionalBlockWeight f π w ∧ v = ∑ B : Finset (Fin n), w B}.Nonempty :=
    ⟨0, fun _ ↦ 0, ⟨fun _ ↦ le_rfl, fun _ _ ↦ rfl, fun _ ↦ by simp⟩, by simp⟩
  refine csSup_le hne ?_
  rintro v ⟨w, hw, rfl⟩
  exact (sum_le_card_of_isPermFractionalBlockWeight hw hS).trans (by exact_mod_cast hScard)

/-- Fractional block sensitivity is at most certificate complexity: `fbs(f) ≤ C(f)`. -/
theorem permFractionalBlockSensitivity_le_permCertificateComplexity {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) :
    permFractionalBlockSensitivity f ≤ (permCertificateComplexity f : ℝ) := by
  refine Finset.sup'_le _ _ fun π _ ↦ ?_
  exact (permFractionalBlockSensitivityAt_le_permCertificateComplexityAt f π).trans
    (by exact_mod_cast Finset.le_sup (f := permCertificateComplexityAt f) (mem_univ π))

/-- Block sensitivity is at most certificate complexity: `bs(f) ≤ C(f)`. -/
theorem permBlockSensitivity_le_permCertificateComplexity {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) :
    permBlockSensitivity f ≤ permCertificateComplexity f := by
  have h := (permBlockSensitivity_le_permFractionalBlockSensitivity f).trans
    (permFractionalBlockSensitivity_le_permCertificateComplexity f)
  exact_mod_cast h

/-- Certificate complexity is at most unambiguous certificate complexity: `C(f) ≤ UC(f)`. -/
theorem permCertificateComplexity_le_permUnambiguousCertificateComplexity {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) :
    permCertificateComplexity f ≤ permUnambiguousCertificateComplexity f := by
  classical
  obtain ⟨C, ⟨hmono, huniq⟩, hwidth⟩ := exists_isPermUnambiguousCertCover_optimal f
  refine Finset.sup_le fun π _ ↦ ?_
  obtain ⟨p, ⟨hpC, hπp⟩, -⟩ := huniq π
  refine Nat.sInf_le ⟨p.image Prod.fst, ?_, Finset.card_image_le.trans (hwidth p hpC)⟩
  intro σ hσ
  refine hmono p hpC σ π (fun x hx ↦ ?_) hπp
  rw [hσ x.1 (mem_image_of_mem Prod.fst hx), hπp x hx]

/-- Degree is at most unambiguous certificate complexity: `deg(f) ≤ UC(f)`. -/
theorem permDegree_le_permUnambiguousCertificateComplexity {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) :
    permDegree f ≤ permUnambiguousCertificateComplexity f := by
  classical
  obtain ⟨C, ⟨hmono, huniq⟩, hwidth⟩ := exists_isPermUnambiguousCertCover_optimal f
  rw [permDegree_le_iff]
  let val (p : Finset (Fin n × Fin n)) : ℝ :=
    if h : ∃ σ : Equiv.Perm (Fin n), ∀ x ∈ p, σ x.1 = x.2
    then Cslib.BitString.bitVal ℝ (f h.choose)
    else 0
  have hdecomp : (fun π ↦ Cslib.BitString.bitVal ℝ (f π)) =
      ∑ p ∈ C, val p • permMonomial ℝ p := by
    funext π
    rw [Finset.sum_apply]
    obtain ⟨p₀, ⟨hp₀C, hπp₀⟩, hp₀uniq⟩ := huniq π
    rw [Finset.sum_eq_single p₀]
    · simp only [Pi.smul_apply, smul_eq_mul, permMonomial_apply, val]
      have hex : ∃ σ : Equiv.Perm (Fin n), ∀ x ∈ p₀, σ x.1 = x.2 := ⟨π, hπp₀⟩
      simp only [hex, ↓reduceDIte, eq_true hπp₀, ↓reduceIte, mul_one]
      rw [hmono p₀ hp₀C hex.choose π hex.choose_spec hπp₀]
    · intro p hpC hpne
      simp only [Pi.smul_apply, smul_eq_mul, permMonomial_apply]
      have hnot : ¬∀ x ∈ p, π x.1 = x.2 := fun h ↦ hpne (hp₀uniq p ⟨hpC, h⟩)
      simp only [eq_false hnot, ↓reduceIte, mul_zero]
    · intro h; exact absurd hp₀C h
  rw [hdecomp]
  exact Submodule.sum_mem _ fun p hpC ↦
    Submodule.smul_mem _ (val p) (permMonomial_mem_permLowDegree (hwidth p hpC))

/-- Approximate degree is at most exact degree for every `ε ≥ 0`. -/
theorem permApproxDegree_le_permDegree {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (f : Equiv.Perm (Fin n) → Bool) :
    permApproxDegree ε f ≤ permDegree f :=
  permApproxDegree_le_of_exists (bitVal_mem_permLowDegree_permDegree f)
    (fun π ↦ by simpa using hε)

/-- Unambiguous partial-permutation cover induced by the leaves of a `PermDecisionTree`. -/
private def treeCertCover {n : ℕ} :
    PermDecisionTree n Bool → Finset (Finset (Fin n × Fin n))
  | .leaf _ => {∅}
  | .queryRow i c => Finset.univ.biUnion fun v ↦ (treeCertCover (c v)).image (insert (i, v))
  | .queryCol j c => Finset.univ.biUnion fun u ↦ (treeCertCover (c u)).image (insert (u, j))

private theorem treeCertCover_spec {n : ℕ} (t : PermDecisionTree n Bool) :
    IsPermUnambiguousCertCover t.eval (treeCertCover t) ∧
      ∀ p ∈ treeCertCover t, p.card ≤ t.depth := by
  induction t with
  | leaf b =>
    refine ⟨⟨fun _ _ _ _ _ _ ↦ rfl, fun π ↦ ?_⟩, fun p hp ↦ ?_⟩
    · refine ⟨∅, ⟨by simp [treeCertCover], fun _ hx ↦ absurd hx (notMem_empty _)⟩, ?_⟩
      rintro q ⟨hq, -⟩
      simpa [treeCertCover] using hq
    · simp only [treeCertCover, mem_singleton] at hp
      subst hp
      simp
  | queryRow i c ih =>
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro p hp π σ hπ hσ
      simp only [treeCertCover, mem_biUnion, mem_univ, true_and, mem_image] at hp
      obtain ⟨v, q, hq, rfl⟩ := hp
      have hπi : π i = v := hπ (i, v) (mem_insert_self _ _)
      have hσi : σ i = v := hσ (i, v) (mem_insert_self _ _)
      simp only [PermDecisionTree.eval_queryRow, hπi, hσi]
      exact (ih v).1.1 q hq π σ
        (fun x hx ↦ hπ x (mem_insert_of_mem hx))
        (fun x hx ↦ hσ x (mem_insert_of_mem hx))
    · intro π
      obtain ⟨q, ⟨hq, hπq⟩, hquniq⟩ := (ih (π i)).1.2 π
      refine ⟨insert (i, π i) q, ⟨?_, ?_⟩, ?_⟩
      · simp only [treeCertCover, mem_biUnion, mem_univ, true_and, mem_image]
        exact ⟨π i, q, hq, rfl⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx'
        · rfl
        · exact hπq x hx'
      · rintro p ⟨hp, hπp⟩
        simp only [treeCertCover, mem_biUnion, mem_univ, true_and, mem_image] at hp
        obtain ⟨v, q', hq', rfl⟩ := hp
        have hv : v = π i := (hπp (i, v) (mem_insert_self _ _)).symm
        subst hv
        have hqq' : q' = q := hquniq q' ⟨hq', fun x hx ↦ hπp x (mem_insert_of_mem hx)⟩
        rw [hqq']
    · intro p hp
      simp only [treeCertCover, mem_biUnion, mem_univ, true_and, mem_image] at hp
      obtain ⟨v, q, hq, rfl⟩ := hp
      have h1 : (insert (i, v) q).card ≤ q.card + 1 := Finset.card_insert_le _ _
      have h2 : q.card ≤ (c v).depth := (ih v).2 q hq
      have h3 : (c v).depth ≤ Finset.univ.sup fun k ↦ (c k).depth :=
        Finset.le_sup (f := fun k ↦ (c k).depth) (mem_univ v)
      simp only [PermDecisionTree.depth_queryRow]
      omega
  | queryCol j c ih =>
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro p hp π σ hπ hσ
      simp only [treeCertCover, mem_biUnion, mem_univ, true_and, mem_image] at hp
      obtain ⟨u, q, hq, rfl⟩ := hp
      have hπuj : π u = j := hπ (u, j) (mem_insert_self _ _)
      have hσuj : σ u = j := hσ (u, j) (mem_insert_self _ _)
      have hπj : π.symm j = u := by rw [← hπuj, Equiv.symm_apply_apply]
      have hσj : σ.symm j = u := by rw [← hσuj, Equiv.symm_apply_apply]
      simp only [PermDecisionTree.eval_queryCol, hπj, hσj]
      exact (ih u).1.1 q hq π σ
        (fun x hx ↦ hπ x (mem_insert_of_mem hx))
        (fun x hx ↦ hσ x (mem_insert_of_mem hx))
    · intro π
      obtain ⟨q, ⟨hq, hπq⟩, hquniq⟩ := (ih (π.symm j)).1.2 π
      refine ⟨insert (π.symm j, j) q, ⟨?_, ?_⟩, ?_⟩
      · simp only [treeCertCover, mem_biUnion, mem_univ, true_and, mem_image]
        exact ⟨π.symm j, q, hq, rfl⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx'
        · simp
        · exact hπq x hx'
      · rintro p ⟨hp, hπp⟩
        simp only [treeCertCover, mem_biUnion, mem_univ, true_and, mem_image] at hp
        obtain ⟨u, q', hq', rfl⟩ := hp
        have hπuj : π u = j := hπp (u, j) (mem_insert_self _ _)
        have hu : u = π.symm j := by rw [← hπuj, Equiv.symm_apply_apply]
        subst hu
        have hqq' : q' = q := hquniq q' ⟨hq', fun x hx ↦ hπp x (mem_insert_of_mem hx)⟩
        rw [hqq']
    · intro p hp
      simp only [treeCertCover, mem_biUnion, mem_univ, true_and, mem_image] at hp
      obtain ⟨u, q, hq, rfl⟩ := hp
      have h1 : (insert (u, j) q).card ≤ q.card + 1 := Finset.card_insert_le _ _
      have h2 : q.card ≤ (c u).depth := (ih u).2 q hq
      have h3 : (c u).depth ≤ Finset.univ.sup fun k ↦ (c k).depth :=
        Finset.le_sup (f := fun k ↦ (c k).depth) (mem_univ u)
      simp only [PermDecisionTree.depth_queryCol]
      omega

/-- Unambiguous certificate complexity is at most decision tree complexity: `UC(f) ≤ D(f)`. -/
theorem permUnambiguousCertificateComplexity_le_permDecisionTreeComplexity {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) :
    permUnambiguousCertificateComplexity f ≤ permDecisionTreeComplexity f := by
  obtain ⟨t, ht, hdepth⟩ := exists_permDecisionTree_optimal f
  have hspec := treeCertCover_spec t
  have hcov : IsPermUnambiguousCertCover f (treeCertCover t) := by
    have heq : t.eval = f := funext ht
    rw [← heq]
    exact hspec.1
  exact Nat.sInf_le ⟨treeCertCover t, hcov, fun p hp ↦ (hspec.2 p hp).trans hdepth⟩

/-! ## Cube embedding and Nisan–Szegedy bounds on `S_n` -/

/-- Product of a family of permutations selected by a Boolean vector `y : Fin m → Bool`. -/
@[expose] def disjointProd {n m : ℕ} (τ : Fin m → Equiv.Perm (Fin n))
    (y : Cslib.BitString m) : Equiv.Perm (Fin n) :=
  (List.ofFn fun k : Fin m ↦ if y k then τ k else 1).prod

/-- List-product formula for `disjointProd`. -/
theorem disjointProd_eq_prod {n m : ℕ} (τ : Fin m → Equiv.Perm (Fin n))
    (y : Cslib.BitString m) :
    disjointProd τ y = (List.ofFn fun k : Fin m ↦ if y k then τ k else 1).prod := rfl

/-- Embedding of the `m`-dimensional Boolean cube into `S_n` via `π` and `m` pairwise
disjoint permutations `τ`. -/
@[expose] def cubeEmbed {n m : ℕ} (π : Equiv.Perm (Fin n))
    (τ : Fin m → Equiv.Perm (Fin n)) (y : Cslib.BitString m) : Equiv.Perm (Fin n) :=
  π * disjointProd τ y

/-- Evaluation formula for `cubeEmbed`. -/
theorem cubeEmbed_apply {n m : ℕ} (π : Equiv.Perm (Fin n))
    (τ : Fin m → Equiv.Perm (Fin n)) (y : Cslib.BitString m) :
    cubeEmbed π τ y = π * disjointProd τ y := rfl

private theorem list_prod_apply_of_forall_fix {α : Type*}
    (L : List (Equiv.Perm α)) (i : α) (hfix : ∀ σ ∈ L, σ i = i) :
    L.prod i = i := by
  induction L with
  | nil => simp
  | cons σ L ih =>
    rw [List.prod_cons, Equiv.Perm.mul_apply, ih (fun τ hτ ↦ hfix τ (List.mem_cons_of_mem σ hτ)),
      hfix σ (List.mem_cons_self ..)]

private theorem list_prod_apply_of_unique_move {n : ℕ}
    (L : List (Equiv.Perm (Fin n))) (σ₀ : Equiv.Perm (Fin n)) (i : Fin n)
    (hmem : ∀ τ ∈ L, τ = σ₀ ∨ (τ i = i ∧ τ (σ₀ i) = σ₀ i))
    (hcount : (L.filter fun τ ↦ decide (τ = σ₀)).length = 1) :
    L.prod i = σ₀ i := by
  induction L with
  | nil => simp at hcount
  | cons τ L ih =>
    rw [List.prod_cons, Equiv.Perm.mul_apply]
    by_cases hτ : τ = σ₀
    · subst hτ
      have hcnt0 : (L.filter fun ρ ↦ decide (ρ = τ)).length = 0 := by
        simp only [List.filter_cons, decide_true, ↓reduceIte, List.length_cons] at hcount
        omega
      have hfixL : ∀ ρ ∈ L, ρ i = i := by
        intro ρ hρ
        rcases hmem ρ (List.mem_cons_of_mem τ hρ) with rfl | hfix
        · have hmemf : ρ ∈ L.filter fun x ↦ decide (x = ρ) :=
            List.mem_filter.mpr ⟨hρ, by simp⟩
          have hpos : 0 < (L.filter fun x ↦ decide (x = ρ)).length :=
            List.length_pos_of_mem hmemf
          omega
        · exact hfix.1
      rw [list_prod_apply_of_forall_fix L i hfixL]
    · have hcnt1 : (L.filter fun ρ ↦ decide (ρ = σ₀)).length = 1 := by
        simp only [List.filter_cons, decide_eq_false hτ, Bool.false_eq_true, ↓reduceIte] at hcount
        exact hcount
      have hfixτ : τ i = i ∧ τ (σ₀ i) = σ₀ i := by
        rcases hmem τ (List.mem_cons_self ..) with h | h
        · exact absurd h hτ
        · exact h
      rw [ih (fun ρ hρ ↦ hmem ρ (List.mem_cons_of_mem τ hρ)) hcnt1, hfixτ.2]

/-- Action of `disjointProd τ y` on a point outside all supports. -/
theorem disjointProd_apply_of_notMem {n m : ℕ} {τ : Fin m → Equiv.Perm (Fin n)}
    (y : Cslib.BitString m) {i : Fin n} (hi : ∀ k, i ∉ (τ k).support) :
    disjointProd τ y i = i := by
  refine list_prod_apply_of_forall_fix _ i fun σ hσ ↦ ?_
  rw [List.mem_ofFn] at hσ
  obtain ⟨k, rfl⟩ := hσ
  split_ifs
  · exact Equiv.Perm.notMem_support.mp (hi k)
  · rfl

/-- Action of `disjointProd τ y` on a point in the support of `τ k` when the `τ` have
pairwise disjoint supports. -/
theorem disjointProd_apply_of_mem {n m : ℕ} {τ : Fin m → Equiv.Perm (Fin n)}
    (hτ : Pairwise fun k l ↦ Disjoint (τ k).support (τ l).support)
    (y : Cslib.BitString m) {k : Fin m} {i : Fin n} (hi : i ∈ (τ k).support) :
    disjointProd τ y i = if y k then τ k i else i := by
  by_cases hyk : y k = true
  · simp only [hyk, ↓reduceIte]
    have hdisj : ∀ l : Fin m, l ≠ k → τ l i = i ∧ τ l (τ k i) = τ k i := by
      intro l hlk
      have hnot1 : i ∉ (τ l).support := Finset.disjoint_left.mp (hτ (Ne.symm hlk)) hi
      have hmem2 : τ k i ∈ (τ k).support := Equiv.Perm.apply_mem_support.mpr hi
      have hnot2 : τ k i ∉ (τ l).support := Finset.disjoint_left.mp (hτ (Ne.symm hlk)) hmem2
      exact ⟨Equiv.Perm.notMem_support.mp hnot1, Equiv.Perm.notMem_support.mp hnot2⟩
    have hne1 : τ k ≠ 1 := by
      intro h1
      rw [h1, Equiv.Perm.support_one] at hi
      exact notMem_empty i hi
    have hcount :
        ((List.ofFn fun l : Fin m ↦ if y l then τ l else 1).filter
          fun σ ↦ decide (σ = τ k)).length = 1 := by
      have hsub : ∀ l : Fin m, decide ((if y l then τ l else 1) = τ k) = (l == k) := by
        intro l
        by_cases hlk : l = k
        · subst hlk; simp [hyk]
        · simp only [beq_eq_false_iff_ne.mpr hlk, decide_eq_false_iff_not]
          split_ifs
          · intro heq
            have hfix : τ l i = i := (hdisj l hlk).1
            rw [heq] at hfix
            exact (Equiv.Perm.mem_support.mp hi) hfix
          · exact hne1.symm
      rw [List.ofFn_eq_map, List.filter_map, List.length_map]
      have hfilt : (List.finRange m).filter
          ((fun σ ↦ decide (σ = τ k)) ∘ fun l : Fin m ↦ if y l then τ l else 1) =
          (List.finRange m).filter (fun l ↦ l == k) :=
        List.filter_congr fun l _ ↦ hsub l
      rw [hfilt, ← List.count_eq_length_filter]
      exact List.count_finRange k
    refine list_prod_apply_of_unique_move _ (τ k) i (fun σ hσ ↦ ?_) hcount
    rw [List.mem_ofFn] at hσ
    obtain ⟨l, rfl⟩ := hσ
    by_cases hlk : l = k
    · subst hlk; left; simp [hyk]
    · right
      split_ifs
      · exact hdisj l hlk
      · simp
  · have hyf : y k = false := Bool.eq_false_iff.mpr hyk
    simp only [hyf, Bool.false_eq_true, ↓reduceIte]
    refine list_prod_apply_of_forall_fix _ i fun σ hσ ↦ ?_
    rw [List.mem_ofFn] at hσ
    obtain ⟨l, rfl⟩ := hσ
    by_cases hlk : l = k
    · subst hlk; simp [hyf]
    · split_ifs
      · exact Equiv.Perm.notMem_support.mp (Finset.disjoint_left.mp (hτ (Ne.symm hlk)) hi)
      · rfl

/-- `disjointProd τ` at the all-`false` vector is `1`. -/
theorem disjointProd_false {n m : ℕ} (τ : Fin m → Equiv.Perm (Fin n)) :
    disjointProd τ (fun _ ↦ false) = 1 := by
  refine Equiv.ext fun i ↦ ?_
  refine list_prod_apply_of_forall_fix _ i fun σ hσ ↦ ?_
  rw [List.mem_ofFn] at hσ
  obtain ⟨k, rfl⟩ := hσ
  simp

/-- `disjointProd τ` at the `k`-th unit vector is `τ k`. -/
theorem disjointProd_single {n m : ℕ} {τ : Fin m → Equiv.Perm (Fin n)}
    (hτ : Pairwise fun k l ↦ Disjoint (τ k).support (τ l).support) (k : Fin m) :
    disjointProd τ (Function.update (fun _ ↦ false) k true) = τ k := by
  refine Equiv.ext fun i ↦ ?_
  by_cases hi : ∃ l, i ∈ (τ l).support
  · obtain ⟨l, hl⟩ := hi
    rw [disjointProd_apply_of_mem hτ _ hl]
    by_cases hlk : l = k
    · subst hlk; simp
    · simp only [Function.update_of_ne hlk, Bool.false_eq_true, ↓reduceIte]
      exact (Equiv.Perm.notMem_support.mp (Finset.disjoint_left.mp (hτ hlk) hl)).symm
  · push Not at hi
    rw [disjointProd_apply_of_notMem _ hi]
    exact (Equiv.Perm.notMem_support.mp (hi k)).symm

/-- Flipping coordinate `k` in `cubeEmbed π τ y` multiplies on the right by `τ k` when
`τ k` is an involution (e.g., a transposition). -/
theorem cubeEmbed_update_of_involutive {n m : ℕ} (π : Equiv.Perm (Fin n))
    {τ : Fin m → Equiv.Perm (Fin n)}
    (hτ : Pairwise fun k l ↦ Disjoint (τ k).support (τ l).support)
    {k : Fin m} (hinv : Function.Involutive (τ k)) (y : Cslib.BitString m) :
    cubeEmbed π τ (Function.update y k (!y k)) = cubeEmbed π τ y * τ k := by
  refine Equiv.ext fun i ↦ ?_
  simp only [cubeEmbed, Equiv.Perm.mul_apply]
  congr 1
  by_cases hi : ∃ l, i ∈ (τ l).support
  · obtain ⟨l, hl⟩ := hi
    by_cases hlk : l = k
    · subst hlk
      have hmem : τ l i ∈ (τ l).support := Equiv.Perm.apply_mem_support.mpr hl
      rw [disjointProd_apply_of_mem hτ _ hl, disjointProd_apply_of_mem hτ _ hmem]
      cases hy : y l <;> simp [hinv i]
    · have hnotk : i ∉ (τ k).support := Finset.disjoint_left.mp (hτ hlk) hl
      rw [Equiv.Perm.notMem_support.mp hnotk]
      rw [disjointProd_apply_of_mem hτ _ hl, disjointProd_apply_of_mem hτ _ hl,
        Function.update_of_ne hlk]
  · push Not at hi
    rw [Equiv.Perm.notMem_support.mp (hi k)]
    rw [disjointProd_apply_of_notMem _ hi, disjointProd_apply_of_notMem _ hi]

/-- Each permutation matrix entry composed with `cubeEmbed π τ` has Boolean degree at most `1`. -/
theorem permMatrix_cubeEmbed_mem_lowDegree {R : Type*} [CommRing R] {n m : ℕ}
    (π : Equiv.Perm (Fin n)) {τ : Fin m → Equiv.Perm (Fin n)}
    (hτ : Pairwise fun k l ↦ Disjoint (τ k).support (τ l).support)
    (p : Fin n × Fin n) :
    (fun y : Cslib.BitString m ↦ permMatrix R (cubeEmbed π τ y) p) ∈
      Cslib.BitString.lowDegree R (Fin m) 1 := by
  by_cases hi : ∃ k, p.1 ∈ (τ k).support
  · obtain ⟨k, hk⟩ := hi
    let c₀ : R := if π p.1 = p.2 then 1 else 0
    let c₁ : R := if π (τ k p.1) = p.2 then 1 else 0
    have heq : (fun y : Cslib.BitString m ↦ permMatrix R (cubeEmbed π τ y) p) =
        (fun _ ↦ c₀) + (c₁ - c₀) •
          (fun y : Cslib.BitString m ↦ Cslib.BitString.bitVal R (y k)) := by
      funext y
      simp only [permMatrix_apply, cubeEmbed_apply, Equiv.Perm.mul_apply,
        disjointProd_apply_of_mem hτ y hk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      cases hy : y k
      · simp [c₀]
      · simp [c₀, c₁]
    rw [heq]
    exact Submodule.add_mem _ (Cslib.BitString.const_mem_lowDegree 1 c₀)
      (Submodule.smul_mem _ (c₁ - c₀) (Cslib.BitString.bitVal_mem_lowDegree (R := R) k))
  · push Not at hi
    have heq : (fun y : Cslib.BitString m ↦ permMatrix R (cubeEmbed π τ y) p) =
        fun _ ↦ permMatrix R π p := by
      funext y
      simp [permMatrix_apply, cubeEmbed_apply, Equiv.Perm.mul_apply,
        disjointProd_apply_of_notMem y hi]
    rw [heq]
    exact Cslib.BitString.const_mem_lowDegree 1 _

/-- Restricting a degree-`≤ d` function on `S_n` along `cubeEmbed π τ` yields a Boolean
function of degree at most `d` on `{0, 1}^m`. -/
theorem comp_cubeEmbed_mem_lowDegree {R : Type*} [CommRing R] {n m d : ℕ}
    (π : Equiv.Perm (Fin n)) {τ : Fin m → Equiv.Perm (Fin n)}
    (hτ : Pairwise fun k l ↦ Disjoint (τ k).support (τ l).support)
    {g : Equiv.Perm (Fin n) → R} (hg : g ∈ permLowDegree R n d) :
    (fun y : Cslib.BitString m ↦ g (cubeEmbed π τ y)) ∈
      Cslib.BitString.lowDegree R (Fin m) d := by
  induction hg using Submodule.span_induction with
  | mem h hh =>
    obtain ⟨S, hS, rfl⟩ := hh
    have hprod : (fun y : Cslib.BitString m ↦ permMonomial R S (cubeEmbed π τ y)) =
        ∏ p ∈ S, (fun y ↦ permMatrix R (cubeEmbed π τ y) p) := by
      funext y
      simp only [Finset.prod_apply, permMonomial_apply, permMatrix_apply]
      rw [Finset.prod_boole]
      convert rfl
    rw [hprod]
    exact Cslib.BitString.lowDegree_mono (by simpa using hS)
      (Cslib.BitString.prod_mem_lowDegree S fun p _ ↦
        permMatrix_cubeEmbed_mem_lowDegree π hτ p)
  | zero => exact Submodule.zero_mem _
  | add g₁ g₂ _ _ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
  | smul c g₁ _ ih => exact Submodule.smul_mem _ c ih

/-- **Nisan–Szegedy on `S_n`**: if `p ∈ permLowDegree ℝ n D` approximates `f` within `ε`,
then `(1 - 2ε) bs(f) ≤ 2 D²`. -/
theorem one_sub_two_mul_mul_permBlockSensitivity_le_of_mem {n D : ℕ}
    {f : Equiv.Perm (Fin n) → Bool} {p : Equiv.Perm (Fin n) → ℝ}
    (hp : p ∈ permLowDegree ℝ n D) {ε : ℝ}
    (hpf : ∀ π, |p π - Cslib.BitString.bitVal ℝ (f π)| ≤ ε) :
    (1 - 2 * ε) * (permBlockSensitivity f : ℝ) ≤ 2 * (D : ℝ) ^ 2 := by
  classical
  obtain ⟨π, -, hπ⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (permBlockSensitivityAt f)
  have hne : (permSensitiveBlockFamilies f π).Nonempty :=
    ⟨∅, mem_permSensitiveBlockFamilies.mpr (by simp)⟩
  obtain ⟨F, hF, hFcard⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [permBlockSensitivity, hπ, permBlockSensitivityAt_eq_sup, hFcard]
  rw [mem_permSensitiveBlockFamilies] at hF
  set m := F.card
  let B : Fin m → Finset (Fin n) := fun k ↦ (F.equivFin.symm k).1
  have hBF (k : Fin m) : B k ∈ F := (F.equivFin.symm k).2
  have hBinj : Function.Injective B := fun k l h ↦ F.equivFin.symm.injective (Subtype.ext h)
  have hBdisj : Pairwise fun k l ↦ Disjoint (B k) (B l) := fun k l hkl ↦
    hF.2 (hBF k) (hBF l) (hBinj.ne hkl)
  have hwit (k : Fin m) : ∃ τ : Equiv.Perm (Fin n), τ.support ⊆ B k ∧ f (π * τ) ≠ f π := by
    obtain ⟨σ, hσ, hne⟩ := hF.1 (B k) (hBF k)
    refine ⟨π⁻¹ * σ, ?_, by simpa using hne⟩
    intro i hi
    by_contra hnot
    have hfix : (π⁻¹ * σ) i = i := by simp [Equiv.Perm.mul_apply, hσ i hnot]
    exact (Equiv.Perm.mem_support.mp hi) hfix
  choose τ hτsupp hτflip using hwit
  have hτdisj : Pairwise fun k l ↦ Disjoint (τ k).support (τ l).support := fun k l hkl ↦
    (hBdisj hkl).mono (hτsupp k) (hτsupp l)
  let g : Cslib.BooleanFunction m := fun y ↦ f (cubeEmbed π τ y)
  let q : Cslib.BitString m → ℝ := fun y ↦ p (cubeEmbed π τ y)
  have hq : q ∈ Cslib.BitString.lowDegree ℝ (Fin m) D :=
    comp_cubeEmbed_mem_lowDegree π hτdisj hp
  have hqg : ∀ y, |q y - Cslib.BitString.bitVal ℝ (g y)| ≤ ε := fun y ↦ hpf (cubeEmbed π τ y)
  have hns := Cslib.QueryComplexity.one_sub_two_mul_mul_blockSensitivity_le_of_mem_lowDegree
    (f := g) hq hqg
  have hsens : m ≤ Cslib.QueryComplexity.blockSensitivity g := by
    have hle1 : Cslib.BitString.sensitivityAt g (fun _ ↦ false) ≤
        Cslib.QueryComplexity.blockSensitivity g :=
      (Cslib.BitString.sensitivityAt_le_sensitivity g _).trans
        (Cslib.QueryComplexity.sensitivity_le_blockSensitivity g)
    refine le_trans ?_ hle1
    have hcard : (Finset.univ : Finset (Fin m)).card ≤
        Cslib.BitString.sensitivityAt g (fun _ ↦ false) := by
      refine Cslib.BitString.card_le_sensitivityAt fun k _ ↦ ?_
      change f (cubeEmbed π τ (Function.update (fun _ ↦ false) k true)) ≠
        f (cubeEmbed π τ (fun _ ↦ false))
      simp only [cubeEmbed, disjointProd_single hτdisj k, disjointProd_false, mul_one]
      exact hτflip k
    simpa using hcard
  rcases le_or_gt (1 - 2 * ε) 0 with hε | hε
  · exact (mul_nonpos_of_nonpos_of_nonneg hε (Nat.cast_nonneg _)).trans (by positivity)
  · exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hsens) hε.le).trans hns

/-- **Nisan–Szegedy for exact degree on `S_n`**: `bs(f) ≤ 2 deg(f)²`. -/
theorem permBlockSensitivity_le_two_mul_permDegree_sq {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) :
    permBlockSensitivity f ≤ 2 * permDegree f ^ 2 := by
  have h := one_sub_two_mul_mul_permBlockSensitivity_le_of_mem (f := f)
    (bitVal_mem_permLowDegree_permDegree f) (ε := 0) (fun π ↦ by simp)
  rw [mul_zero, sub_zero, one_mul] at h
  exact_mod_cast h

/-- **Nisan–Szegedy for approximate degree on `S_n`**: `bs(f) ≤ 6 adeg_{1/3}(f)²`. -/
theorem permBlockSensitivity_le_six_mul_permApproxDegree_sq {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) :
    permBlockSensitivity f ≤ 6 * permApproxDegree (1 / 3) f ^ 2 := by
  obtain ⟨p, hp, hpf⟩ := exists_mem_permLowDegree_permApproxDegree (ε := 1 / 3) (by norm_num) f
  have h := one_sub_two_mul_mul_permBlockSensitivity_le_of_mem (f := f) hp hpf
  have h' : (permBlockSensitivity f : ℝ) ≤ 6 * (permApproxDegree (1 / 3) f : ℝ) ^ 2 := by
    linarith
  exact_mod_cast h'

/-! ## Minimal sensitive blocks and Nisan's certificate bound on `S_n` -/

/-- A sensitive block `B` is minimal if no proper subset of `B` is a sensitive block. -/
private def IsMinimalSensitiveBlock {n : ℕ} (f : Equiv.Perm (Fin n) → Bool)
    (π : Equiv.Perm (Fin n)) (B : Finset (Fin n)) : Prop :=
  IsPermSensitiveBlock f π B ∧ ∀ B' ⊂ B, ¬IsPermSensitiveBlock f π B'

/-- Every sensitive block contains a minimal sensitive block. -/
private theorem exists_minimalSensitiveBlock_subset {n : ℕ} {f : Equiv.Perm (Fin n) → Bool}
    {π : Equiv.Perm (Fin n)} {B : Finset (Fin n)} (hB : IsPermSensitiveBlock f π B) :
    ∃ B' ⊆ B, IsMinimalSensitiveBlock f π B' := by
  classical
  induction hcard : B.card using Nat.strong_induction_on generalizing B with
  | ind k ih =>
    by_cases hmin : ∀ B' ⊂ B, ¬IsPermSensitiveBlock f π B'
    · exact ⟨B, Subset.rfl, hB, hmin⟩
    · push Not at hmin
      obtain ⟨B₁, hB₁ss, hB₁⟩ := hmin
      have hlt : B₁.card < k := hcard ▸ Finset.card_lt_card hB₁ss
      obtain ⟨B', hB'sub, hB'min⟩ := ih B₁.card hlt hB₁ rfl
      exact ⟨B', hB'sub.trans hB₁ss.1, hB'min⟩

/-- **Minimal sensitive block size bound on `S_n`**: every minimal sensitive block has
cardinality at most `3 * s(f)`. -/
theorem card_le_three_mul_permSensitivity_of_minimal {n : ℕ} {f : Equiv.Perm (Fin n) → Bool}
    {π : Equiv.Perm (Fin n)} {B : Finset (Fin n)}
    (hB : IsPermSensitiveBlock f π B) (hmin : ∀ B' ⊂ B, ¬IsPermSensitiveBlock f π B') :
    B.card ≤ 3 * permSensitivity f := by
  classical
  obtain ⟨σ, hσ, hne⟩ := hB
  let τ : Equiv.Perm (Fin n) := π⁻¹ * σ
  have hτsub : τ.support ⊆ B := by
    intro i hi
    by_contra hnot
    have hfix : τ i = i := by simp [τ, Equiv.Perm.mul_apply, hσ i hnot]
    exact (Equiv.Perm.mem_support.mp hi) hfix
  have hτsupp : τ.support = B := by
    apply Subset.antisymm hτsub
    by_contra hnot
    have hss : τ.support ⊂ B := Finset.ssubset_iff_subset_ne.mpr
      ⟨hτsub, fun heq ↦ hnot heq.symm.subset⟩
    refine hmin τ.support hss ⟨σ, fun i hi ↦ ?_, hne⟩
    have hfix : τ i = i := Equiv.Perm.notMem_support.mp hi
    have h' := congrArg π hfix
    simpa [τ, Equiv.Perm.mul_apply] using h'
  have hswap : ∀ a ∈ B, IsPermSensitiveSwap f σ {a, τ a} := by
    intro a ha
    have hane : a ≠ τ a := (Equiv.Perm.mem_support.mp (hτsupp ▸ ha)).symm
    refine ⟨a, τ a, hane, rfl, ?_⟩
    have hagree : ∀ i ∉ B.erase (τ a), (σ * Equiv.swap a (τ a)) i = π i := by
      intro i hi
      by_cases hiτ : i = τ a
      · subst hiτ
        have hσa : σ a = π (τ a) := by simp [τ, Equiv.Perm.mul_apply]
        simp [Equiv.Perm.mul_apply, hσa]
      · have hiB : i ∉ B := fun h ↦ hi (mem_erase.mpr ⟨hiτ, h⟩)
        have hia : i ≠ a := fun h ↦ hiB (h ▸ ha)
        simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hia hiτ, hσ i hiB]
    have hmemτ : τ a ∈ B := hτsupp ▸ Equiv.Perm.apply_mem_support.mpr (hτsupp ▸ ha)
    have hss : B.erase (τ a) ⊂ B := Finset.erase_ssubset hmemτ
    have heq : f (σ * Equiv.swap a (τ a)) = f π := by
      by_contra hflip
      exact hmin (B.erase (τ a)) hss ⟨σ * Equiv.swap a (τ a), hagree, hflip⟩
    rw [heq]
    exact hne.symm
  let good : Finset (Finset (Fin n)) :=
    B.powerset.filter fun A ↦
      (A : Set (Fin n)).Pairwise fun a b ↦ Disjoint ({a, τ a} : Finset (Fin n)) {b, τ b}
  have hgood_ne : good.Nonempty := ⟨∅, by simp [good]⟩
  obtain ⟨A, hA, hAmax⟩ := Finset.exists_max_image good Finset.card hgood_ne
  simp only [good, mem_filter, mem_powerset] at hA
  let U : Finset (Fin n) := A.biUnion fun a ↦ {a, τ a}
  have hA_le_s : A.card ≤ permSensitivity f := by
    let F : Finset (Finset (Fin n)) := A.image fun a ↦ ({a, τ a} : Finset (Fin n))
    have hFcard : F.card = A.card := by
      refine Finset.card_image_of_injOn fun a ha b hb hab ↦ ?_
      by_contra hneab
      have hdisj := hA.2 ha hb hneab
      have ha_in : a ∈ ({b, τ b} : Finset (Fin n)) := hab ▸ mem_insert_self a _
      exact Finset.disjoint_left.mp hdisj (mem_insert_self a _) ha_in
    have hFmem : F ∈ permSensitiveSwapFamilies f σ := by
      rw [mem_permSensitiveSwapFamilies]
      refine ⟨?_, ?_⟩
      · intro e he
        obtain ⟨a, ha, rfl⟩ := mem_image.mp he
        exact hswap a (hA.1 ha)
      · intro e₁ he₁ e₂ he₂ hne12
        obtain ⟨a, ha, rfl⟩ := mem_image.mp he₁
        obtain ⟨b, hb, rfl⟩ := mem_image.mp he₂
        have hneab : a ≠ b := fun h ↦ hne12 (by rw [h])
        exact hA.2 ha hb hneab
    have h1 : F.card ≤ permSensitivityAt f σ := Finset.le_sup (f := Finset.card) hFmem
    have h2 : permSensitivityAt f σ ≤ permSensitivity f := Finset.le_sup (mem_univ σ)
    omega
  have hU_le : U.card ≤ 2 * A.card := by
    have h1 : U.card ≤ ∑ a ∈ A, ({a, τ a} : Finset (Fin n)).card := Finset.card_biUnion_le
    have h2 : ∑ a ∈ A, ({a, τ a} : Finset (Fin n)).card ≤ ∑ _a ∈ A, 2 :=
      Finset.sum_le_sum fun a _ ↦ Finset.card_le_two
    simpa [mul_comm] using h1.trans h2
  have hmap : (B \ U).image τ ⊆ A := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨hxB, hxU⟩ := mem_sdiff.mp hx
    have hnot_disj : ¬∀ a ∈ A, Disjoint ({x, τ x} : Finset (Fin n)) {a, τ a} := by
      intro hdisj
      have hxA : x ∉ A := fun h ↦ hxU (mem_biUnion.mpr ⟨x, h, mem_insert_self x _⟩)
      have hmem_good : insert x A ∈ good := by
        simp only [good, mem_filter, mem_powerset]
        refine ⟨Finset.insert_subset hxB hA.1, ?_⟩
        intro a ha b hb hneab
        rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
        · exact absurd rfl hneab
        · exact hdisj b hb'
        · exact (hdisj a ha').symm
        · exact hA.2 ha' hb' hneab
      have hle := hAmax (insert x A) hmem_good
      rw [Finset.card_insert_of_notMem hxA] at hle
      omega
    push Not at hnot_disj
    obtain ⟨a, haA, hnd⟩ := hnot_disj
    obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp hnd
    have hz_ne_x : z ≠ x := fun hzx ↦ hxU (mem_biUnion.mpr ⟨a, haA, hzx ▸ hz2⟩)
    have hz_eq : z = τ x := by
      simp only [mem_insert, mem_singleton] at hz1
      exact hz1.resolve_left hz_ne_x
    rw [hz_eq] at hz2
    simp only [mem_insert, mem_singleton] at hz2
    rcases hz2 with hτxa | hτxτa
    · exact hτxa ▸ haA
    · have hxa : x = a := τ.injective hτxτa
      subst hxa
      exact absurd (mem_biUnion.mpr ⟨x, haA, mem_insert_self x _⟩) hxU
  have hdiff_le : (B \ U).card ≤ A.card := by
    calc (B \ U).card
        = ((B \ U).image τ).card := (Finset.card_image_of_injective _ τ.injective).symm
      _ ≤ A.card := Finset.card_le_card hmap
  have hB_le : B.card ≤ U.card + (B \ U).card := by
    have hsub : B ⊆ U ∪ (B \ U) := fun x hx ↦ by
      by_cases hxU : x ∈ U
      · exact mem_union_left _ hxU
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hx, hxU⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

/-- **Nisan's certificate bound on `S_n`**: `C(f) ≤ 3 s(f) bs(f)`. -/
theorem permCertificateComplexity_le_three_mul_sens_mul_bs {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) :
    permCertificateComplexity f ≤ 3 * permSensitivity f * permBlockSensitivity f := by
  classical
  refine Finset.sup_le fun π _ ↦ ?_
  let minFams : Finset (Finset (Finset (Fin n))) :=
    Finset.univ.filter fun F ↦
      (∀ B ∈ F, IsMinimalSensitiveBlock f π B) ∧
        (F : Set (Finset (Fin n))).Pairwise Disjoint
  have hne : minFams.Nonempty := ⟨∅, by simp [minFams]⟩
  obtain ⟨F, hF, hFmax⟩ := Finset.exists_max_image minFams Finset.card hne
  simp only [minFams, mem_filter, mem_univ, true_and] at hF
  let S : Finset (Fin n) := F.biUnion id
  have hScert : IsPermCertificate f π S := by
    intro σ hσ
    by_contra hflip
    have hblock : IsPermSensitiveBlock f π Sᶜ :=
      ⟨σ, fun i hi ↦ hσ i (by simpa using hi), hflip⟩
    obtain ⟨B₀, hB₀sub, hB₀min⟩ := exists_minimalSensitiveBlock_subset hblock
    have hdisj : ∀ B ∈ F, Disjoint B₀ B := fun B hBF ↦ by
      refine Finset.disjoint_left.mpr fun i hiB₀ hiB ↦ ?_
      have hiSc : i ∈ Sᶜ := hB₀sub hiB₀
      have hiS : i ∈ S := mem_biUnion.mpr ⟨B, hBF, hiB⟩
      exact (mem_compl.mp hiSc) hiS
    have hB₀not : B₀ ∉ F := by
      intro hmem
      have hd := hdisj B₀ hmem
      have hneB₀ : B₀.Nonempty := by
        obtain ⟨σ', hσ', hne'⟩ := hB₀min.1
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have heq : σ' = π := Equiv.ext fun i ↦ hσ' i (by simp [hemp])
        exact hne' (by rw [heq])
      obtain ⟨i, hi⟩ := hneB₀
      exact Finset.disjoint_left.mp hd hi hi
    have hmem' : insert B₀ F ∈ minFams := by
      simp only [minFams, mem_filter, mem_univ, true_and]
      refine ⟨fun B hB ↦ (mem_insert.mp hB).elim (fun h ↦ h ▸ hB₀min) (hF.1 B), ?_⟩
      intro B₁ hB₁ B₂ hB₂ hne12
      rcases mem_insert.mp hB₁ with rfl | h1 <;> rcases mem_insert.mp hB₂ with rfl | h2
      · exact absurd rfl hne12
      · exact hdisj B₂ h2
      · exact (hdisj B₁ h1).symm
      · exact hF.2 h1 h2 hne12
    have hle := hFmax (insert B₀ F) hmem'
    rw [Finset.card_insert_of_notMem hB₀not] at hle
    omega
  have hF_le_bs : F.card ≤ permBlockSensitivity f := by
    have hFmem : F ∈ permSensitiveBlockFamilies f π := by
      rw [mem_permSensitiveBlockFamilies]
      exact ⟨fun B hB ↦ (hF.1 B hB).1, hF.2⟩
    exact (Finset.le_sup (f := Finset.card) hFmem).trans
      (Finset.le_sup (f := permBlockSensitivityAt f) (mem_univ π))
  have hScard : S.card ≤ 3 * permSensitivity f * permBlockSensitivity f := by
    calc S.card ≤ ∑ B ∈ F, B.card := Finset.card_biUnion_le
      _ ≤ ∑ _B ∈ F, 3 * permSensitivity f :=
        Finset.sum_le_sum fun B hB ↦
          card_le_three_mul_permSensitivity_of_minimal (hF.1 B hB).1 (hF.1 B hB).2
      _ = F.card * (3 * permSensitivity f) := by simp
      _ ≤ permBlockSensitivity f * (3 * permSensitivity f) :=
        Nat.mul_le_mul_right _ hF_le_bs
      _ = 3 * permSensitivity f * permBlockSensitivity f := by ring
  exact Nat.sInf_le ⟨S, hScert, hScard⟩

/-- Corollary: `C(f) ≤ 3 bs(f)²`. -/
theorem permCertificateComplexity_le_three_mul_bs_sq {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) :
    permCertificateComplexity f ≤ 3 * permBlockSensitivity f ^ 2 := by
  have h1 := permCertificateComplexity_le_three_mul_sens_mul_bs f
  have h2 := permSensitivity_le_permBlockSensitivity f
  have h3 : 3 * permSensitivity f * permBlockSensitivity f ≤
      3 * permBlockSensitivity f * permBlockSensitivity f :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 h2)
  exact h1.trans (h3.trans_eq (by ring))

/-- Corollary: `C(f) ≤ 12 deg(f)⁴`. -/
theorem permCertificateComplexity_le_twelve_mul_permDegree_pow_four {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) :
    permCertificateComplexity f ≤ 12 * permDegree f ^ 4 := by
  have h1 := permCertificateComplexity_le_three_mul_bs_sq f
  have h2 := permBlockSensitivity_le_two_mul_permDegree_sq f
  have h3 : 3 * permBlockSensitivity f ^ 2 ≤ 3 * (2 * permDegree f ^ 2) ^ 2 :=
    Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left h2 2)
  exact h1.trans (h3.trans_eq (by ring))

/-! ## Beals–Buhrman–Cleve–Mosca–de Wolf decision tree bound on `S_n` -/

/-- A permutation `π` matches a partial permutation `P ⊆ Fin n × Fin n`. -/
private def Matches {n : ℕ} (π : Equiv.Perm (Fin n)) (P : Finset (Fin n × Fin n)) : Prop :=
  ∀ x ∈ P, π x.1 = x.2

/-- Disjoint families of sensitive blocks at `π` avoiding `P.image Prod.fst`. -/
private noncomputable def bsFamsUnder {n : ℕ} (f : Equiv.Perm (Fin n) → Bool)
    (P : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n)) :
    Finset (Finset (Finset (Fin n))) :=
  @Finset.filter _
    (fun F : Finset (Finset (Fin n)) ↦
      (∀ B ∈ F, IsPermSensitiveBlock f π B ∧ Disjoint B (P.image Prod.fst)) ∧
        (F : Set (Finset (Fin n))).Pairwise Disjoint)
    (Classical.decPred _) Finset.univ

/-- Block sensitivity of `f` at `π` restricted to blocks disjoint from `P.image Prod.fst`. -/
private noncomputable def bsAtUnder {n : ℕ} (f : Equiv.Perm (Fin n) → Bool)
    (P : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n)) : ℕ :=
  (bsFamsUnder f P π).sup Finset.card

/-- Value-`b` block sensitivity of `f` restricted to permutations matching `P`. -/
private noncomputable def bsOnUnder {n : ℕ} (f : Equiv.Perm (Fin n) → Bool)
    (P : Finset (Fin n × Fin n)) (b : Bool) : ℕ :=
  (@Finset.filter _ (fun π : Equiv.Perm (Fin n) ↦ Matches π P ∧ f π = b)
    (Classical.decPred _) Finset.univ).sup (bsAtUnder f P)

/-- Query a list of row indices `L`, extending `P` with `(i, π i)`, then invoke `k`. -/
private def queryRowList {n : ℕ} :
    List (Fin n) → Finset (Fin n × Fin n) →
      (Finset (Fin n × Fin n) → PermDecisionTree n Bool) → PermDecisionTree n Bool
  | [], P, k => k P
  | i :: L, P, k => .queryRow i fun v ↦ queryRowList L (insert (i, v) P) k

/-- Query a list of column indices `L`, extending `P` with `(π⁻¹ j, j)`, then invoke `k`. -/
private def queryColList {n : ℕ} :
    List (Fin n) → Finset (Fin n × Fin n) →
      (Finset (Fin n × Fin n) → PermDecisionTree n Bool) → PermDecisionTree n Bool
  | [], P, k => k P
  | j :: L, P, k => .queryCol j fun u ↦ queryColList L (insert (u, j) P) k

private theorem queryRowList_depth {n : ℕ} (L : List (Fin n)) (P : Finset (Fin n × Fin n))
    (k : Finset (Fin n × Fin n) → PermDecisionTree n Bool) {d : ℕ}
    (hk : ∀ Q, (k Q).depth ≤ d) :
    (queryRowList L P k).depth ≤ L.length + d := by
  induction L generalizing P with
  | nil => simpa [queryRowList] using hk P
  | cons i L ih =>
    simp only [queryRowList, PermDecisionTree.depth_queryRow, List.length_cons]
    have hsup : (Finset.univ.sup fun v ↦ (queryRowList L (insert (i, v) P) k).depth) ≤
        L.length + d := Finset.sup_le fun v _ ↦ ih (insert (i, v) P)
    omega

private theorem queryColList_depth {n : ℕ} (L : List (Fin n)) (P : Finset (Fin n × Fin n))
    (k : Finset (Fin n × Fin n) → PermDecisionTree n Bool) {d : ℕ}
    (hk : ∀ Q, (k Q).depth ≤ d) :
    (queryColList L P k).depth ≤ L.length + d := by
  induction L generalizing P with
  | nil => simpa [queryColList] using hk P
  | cons j L ih =>
    simp only [queryColList, PermDecisionTree.depth_queryCol, List.length_cons]
    have hsup : (Finset.univ.sup fun u ↦ (queryColList L (insert (u, j) P) k).depth) ≤
        L.length + d := Finset.sup_le fun u _ ↦ ih (insert (u, j) P)
    omega

private theorem queryRowList_eval {n : ℕ} (L : List (Fin n)) (P : Finset (Fin n × Fin n))
    (k : Finset (Fin n × Fin n) → PermDecisionTree n Bool) (π : Equiv.Perm (Fin n)) :
    (queryRowList L P k).eval π =
      (k (P ∪ (L.toFinset.image fun i ↦ (i, π i)))).eval π := by
  induction L generalizing P with
  | nil => simp [queryRowList]
  | cons i L ih =>
    simp only [queryRowList, PermDecisionTree.eval_queryRow]
    rw [ih (insert (i, π i) P)]
    congr 2
    ext x
    simp [or_left_comm]

private theorem queryColList_eval {n : ℕ} (L : List (Fin n)) (P : Finset (Fin n × Fin n))
    (k : Finset (Fin n × Fin n) → PermDecisionTree n Bool) (π : Equiv.Perm (Fin n)) :
    (queryColList L P k).eval π =
      (k (P ∪ (L.toFinset.image fun j ↦ (π.symm j, j)))).eval π := by
  induction L generalizing P with
  | nil => simp [queryColList]
  | cons j L ih =>
    simp only [queryColList, PermDecisionTree.eval_queryCol]
    rw [ih (insert (π.symm j, j) P)]
    congr 2
    ext x
    simp [or_left_comm]

/-- Given a 1-input `w` matching `P` with certificate `S` (under `P`, disjoint from
`P.image Prod.fst`) and a refined partial permutation `Q ⊇ P` capturing rows `S` and columns
`w '' S`, the 0-block sensitivity strictly drops at every 0-input matching `Q`. -/
private theorem bsAtUnder_lt_after_query {n : ℕ} (f : Equiv.Perm (Fin n) → Bool)
    (P : Finset (Fin n × Fin n)) (w : Equiv.Perm (Fin n)) (hwP : Matches w P) (hw1 : f w = true)
    (S : Finset (Fin n))
    (hScert : ∀ σ, Matches σ P → (∀ i ∈ S, σ i = w i) → f σ = f w)
    (hSdisj : Disjoint S (P.image Prod.fst))
    (Q : Finset (Fin n × Fin n)) (hPQ : P ⊆ Q)
    (hQrow : ∀ i ∈ S, ∀ π, Matches π Q → (i, π i) ∈ Q)
    (hQcol : ∀ i ∈ S, ∀ π, Matches π Q → (π.symm (w i), w i) ∈ Q)
    (π : Equiv.Perm (Fin n)) (hπQ : Matches π Q) (hπ0 : f π = false) :
    bsAtUnder f Q π + 1 ≤ bsAtUnder f P π := by
  have hπP : Matches π P := fun x hx ↦ hπQ x (hPQ hx)
  let I_new : Finset (Fin n) := Q.image Prod.fst \ P.image Prod.fst
  have hSI : S ⊆ I_new := fun i hiS ↦
    mem_sdiff.mpr ⟨mem_image.mpr ⟨(i, π i), hQrow i hiS π hπQ, rfl⟩,
      Finset.disjoint_left.mp hSdisj hiS⟩
  have hwI : S.image w ⊆ I_new.image π := by
    intro y hy
    obtain ⟨i, hiS, rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨π.symm (w i), mem_sdiff.mpr ⟨?_, ?_⟩, by simp⟩
    · exact mem_image.mpr ⟨(π.symm (w i), w i), hQcol i hiS π hπQ, rfl⟩
    · intro hmemP
      obtain ⟨x, hxP, hx1⟩ := mem_image.mp hmemP
      have h1 : w x.1 = w i := by
        rw [hwP x hxP, ← hπP x hxP, hx1, Equiv.apply_symm_apply]
      exact Finset.disjoint_left.mp hSdisj hiS
        ((w.injective h1) ▸ mem_image_of_mem Prod.fst hxP)
  have hcard_eq : (I_new \ S).card = (I_new.image π \ S.image w).card := by
    rw [Finset.card_sdiff_of_subset hSI, Finset.card_sdiff_of_subset hwI,
      Finset.card_image_of_injective _ π.injective,
      Finset.card_image_of_injective _ w.injective]
  let e : (I_new \ S : Finset (Fin n)) ≃ (I_new.image π \ S.image w : Finset (Fin n)) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcard_eq])
  let gFun : Fin n → Fin n := fun i ↦
    if hiS : i ∈ S then w i
    else if hiI : i ∈ I_new then (e ⟨i, mem_sdiff.mpr ⟨hiI, hiS⟩⟩).1
    else π i
  have hgInj : Function.Injective gFun := by
    intro a b hab
    simp only [gFun] at hab
    by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S
    · simp only [haS, hbS, ↓reduceDIte] at hab; exact w.injective hab
    · by_cases hbI : b ∈ I_new
      · simp only [haS, hbS, hbI, ↓reduceDIte] at hab
        exact absurd (mem_image_of_mem w haS)
          (mem_sdiff.mp (hab ▸ (e ⟨b, mem_sdiff.mpr ⟨hbI, hbS⟩⟩).2)).2
      · simp only [haS, hbS, hbI, ↓reduceDIte] at hab
        obtain ⟨c, hcI, hc⟩ := mem_image.mp (hwI (hab ▸ mem_image_of_mem w haS))
        exact absurd (π.injective hc ▸ hcI) hbI
    · by_cases haI : a ∈ I_new
      · simp only [haS, hbS, haI, ↓reduceDIte] at hab
        exact absurd (mem_image_of_mem w hbS)
          (mem_sdiff.mp (hab.symm ▸ (e ⟨a, mem_sdiff.mpr ⟨haI, haS⟩⟩).2)).2
      · simp only [haS, hbS, haI, ↓reduceDIte] at hab
        obtain ⟨c, hcI, hc⟩ := mem_image.mp (hwI (hab.symm ▸ mem_image_of_mem w hbS))
        exact absurd (π.injective hc ▸ hcI) haI
    · by_cases haI : a ∈ I_new <;> by_cases hbI : b ∈ I_new
      · simp only [haS, hbS, haI, hbI, ↓reduceDIte] at hab
        exact congrArg Subtype.val (e.injective (Subtype.ext hab))
      · simp only [haS, hbS, haI, hbI, ↓reduceDIte] at hab
        obtain ⟨c, hcI, hc⟩ := mem_image.mp
          (mem_sdiff.mp (hab ▸ (e ⟨a, mem_sdiff.mpr ⟨haI, haS⟩⟩).2)).1
        exact absurd (π.injective hc ▸ hcI) hbI
      · simp only [haS, hbS, haI, hbI, ↓reduceDIte] at hab
        obtain ⟨c, hcI, hc⟩ := mem_image.mp
          (mem_sdiff.mp (hab.symm ▸ (e ⟨b, mem_sdiff.mpr ⟨hbI, hbS⟩⟩).2)).1
        exact absurd (π.injective hc ▸ hcI) haI
      · simp only [haS, hbS, haI, hbI, ↓reduceDIte] at hab; exact π.injective hab
  let σ : Equiv.Perm (Fin n) :=
    Equiv.ofBijective gFun ((Finite.injective_iff_bijective).mp hgInj)
  have hσ_out : ∀ i ∉ I_new, σ i = π i := fun i hi ↦ by
    have hiS : i ∉ S := fun h ↦ hi (hSI h)
    simp [σ, gFun, hiS, hi]
  have hσ_onS : ∀ i ∈ S, σ i = w i := fun i hiS ↦ by simp [σ, gFun, hiS]
  have hσP : Matches σ P := fun x hx ↦ by
    have hxnot : x.1 ∉ I_new := fun h ↦
      (mem_sdiff.mp h).2 (mem_image_of_mem Prod.fst hx)
    rw [hσ_out x.1 hxnot, hπP x hx]
  have hfσ : f σ = true := by rw [hScert σ hσP hσ_onS, hw1]
  have hI_sens : IsPermSensitiveBlock f π I_new :=
    ⟨σ, hσ_out, by rw [hfσ, hπ0]; decide⟩
  have hneQ : (bsFamsUnder f Q π).Nonempty := ⟨∅, by simp [bsFamsUnder]⟩
  obtain ⟨F, hF, hFcard⟩ := Finset.exists_mem_eq_sup (bsFamsUnder f Q π) hneQ Finset.card
  rw [bsAtUnder, hFcard]
  simp only [bsFamsUnder, mem_filter, mem_univ, true_and] at hF
  have hI_disjF : ∀ B ∈ F, Disjoint I_new B := fun B hBF ↦
    ((hF.1 B hBF).2.symm).mono_left Finset.sdiff_subset
  have hI_notMem : I_new ∉ F := by
    intro hmem
    have hd := hI_disjF I_new hmem
    have hneI : I_new.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have heq : σ = π := Equiv.ext fun i ↦ hσ_out i (by simp [hemp])
      rw [heq, hπ0] at hfσ
      cases hfσ
    obtain ⟨i, hi⟩ := hneI
    exact Finset.disjoint_left.mp hd hi hi
  have hmemP : insert I_new F ∈ bsFamsUnder f P π := by
    simp only [bsFamsUnder, mem_filter, mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · intro B hB
      rcases mem_insert.mp hB with rfl | hBF
      · exact ⟨hI_sens, Finset.sdiff_disjoint⟩
      · exact ⟨(hF.1 B hBF).1, (hF.1 B hBF).2.mono_right (Finset.image_subset_image hPQ)⟩
    · intro B₁ hB₁ B₂ hB₂ hne12
      rcases mem_insert.mp hB₁ with rfl | h1 <;> rcases mem_insert.mp hB₂ with rfl | h2
      · exact absurd rfl hne12
      · exact hI_disjF B₂ h2
      · exact (hI_disjF B₁ h1).symm
      · exact hF.2 h1 h2 hne12
  have hle : (insert I_new F).card ≤ bsAtUnder f P π := Finset.le_sup (f := Finset.card) hmemP
  rw [Finset.card_insert_of_notMem hI_notMem] at hle
  exact hle

/-- Inductive Beals et al. decision tree construction under partial permutation `P`. -/
private theorem exists_tree_under {n : ℕ} (f : Equiv.Perm (Fin n) → Bool) :
    ∀ (k : ℕ) (P : Finset (Fin n × Fin n)),
      bsOnUnder f P false ≤ k →
      ∃ t : PermDecisionTree n Bool,
        (∀ π, Matches π P → t.eval π = f π) ∧
        t.depth ≤ 2 * k * permCertificateComplexityOn f true := by
  intro k
  induction k with
  | zero =>
    intro P hP
    by_cases h0 : ∃ π, Matches π P ∧ f π = false
    · obtain ⟨π₀, hπ₀P, hπ₀0⟩ := h0
      refine ⟨.leaf false, fun π hπP ↦ ?_, by simp⟩
      simp only [PermDecisionTree.eval_leaf]
      by_contra hne
      have h1 : f π = true := by cases h : f π <;> simp_all
      have hBblock : IsPermSensitiveBlock f π₀ (P.image Prod.fst)ᶜ :=
        ⟨π, fun i hi ↦ by
          have hiP : i ∈ P.image Prod.fst := by simpa using hi
          obtain ⟨x, hxP, rfl⟩ := mem_image.mp hiP
          rw [hπP x hxP, hπ₀P x hxP], by rw [h1, hπ₀0]; decide⟩
      have hmem : ({(P.image Prod.fst)ᶜ} : Finset (Finset (Fin n))) ∈ bsFamsUnder f P π₀ := by
        simp only [bsFamsUnder, mem_filter, mem_univ, true_and]
        refine ⟨fun B hB ↦ ?_, by simp⟩
        rw [mem_singleton.mp hB]
        exact ⟨hBblock, disjoint_compl_left⟩
      have hge1 : 1 ≤ bsAtUnder f P π₀ :=
        (by simp : 1 = ({(P.image Prod.fst)ᶜ} : Finset (Finset (Fin n))).card).trans_le
          (Finset.le_sup (f := Finset.card) hmem)
      have hπ₀mem : π₀ ∈ @Finset.filter _ (fun π : Equiv.Perm (Fin n) ↦ Matches π P ∧ f π = false)
          (Classical.decPred _) Finset.univ := by
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨hπ₀P, hπ₀0⟩
      have hle0 : bsAtUnder f P π₀ ≤ 0 :=
        (Finset.le_sup (f := bsAtUnder f P) hπ₀mem).trans hP
      omega
    · push Not at h0
      refine ⟨.leaf true, fun π hπP ↦ ?_, by simp⟩
      simp only [PermDecisionTree.eval_leaf]
      cases h : f π
      · exact absurd h (h0 π hπP)
      · rfl
  | succ k ih =>
    intro P hP
    by_cases h1 : ∃ w, Matches w P ∧ f w = true
    · obtain ⟨w, hwP, hw1⟩ := h1
      obtain ⟨S₀, hS₀cert, hS₀card⟩ := exists_isPermCertificate_at f w
      let S : Finset (Fin n) := S₀ \ P.image Prod.fst
      have hSdisj : Disjoint S (P.image Prod.fst) := Finset.sdiff_disjoint
      have hScard : S.card ≤ permCertificateComplexityOn f true :=
        (Finset.card_le_card Finset.sdiff_subset).trans
          (hS₀card.trans (permCertificateComplexityAt_le_on f hw1))
      let rowList : List (Fin n) := S.toList
      let colList : List (Fin n) := rowList.map w
      have hrowLen : rowList.length = S.card := Finset.length_toList S
      have hcolLen : colList.length = S.card := by simp [colList, hrowLen]
      let cont : Finset (Fin n × Fin n) → PermDecisionTree n Bool := fun Q ↦
        if hQ : bsOnUnder f Q false ≤ k then
          (ih Q hQ).choose
        else
          .leaf false
      have hcont_depth : ∀ Q, (cont Q).depth ≤ 2 * k * permCertificateComplexityOn f true := by
        intro Q
        simp only [cont]
        split_ifs with hQ
        · exact (ih Q hQ).choose_spec.2
        · simp
      let t : PermDecisionTree n Bool :=
        queryRowList rowList P fun Q₁ ↦ queryColList colList Q₁ cont
      refine ⟨t, fun π hπP ↦ ?_, ?_⟩
      · simp only [t, queryRowList_eval, queryColList_eval]
        set Q := (P ∪ (rowList.toFinset.image fun i ↦ (i, π i))) ∪
          (colList.toFinset.image fun j ↦ (π.symm j, j))
        have hπQ : Matches π Q := by
          intro x hx
          simp only [Q, mem_union, mem_image, List.mem_toFinset] at hx
          rcases hx with (hxP | ⟨i, -, rfl⟩) | ⟨j, -, rfl⟩
          · exact hπP x hxP
          · rfl
          · simp
        have hPQ : P ⊆ Q := Subset.trans subset_union_left subset_union_left
        have hQbs : bsOnUnder f Q false ≤ k := by
          refine Finset.sup_le fun π' hπ' ↦ ?_
          simp only [mem_filter, mem_univ, true_and] at hπ'
          obtain ⟨hπ'Q, hπ'0⟩ := hπ'
          have hπ'P : Matches π' P := fun x hx ↦ hπ'Q x (hPQ hx)
          have hπ'mem : π' ∈ @Finset.filter _
              (fun π : Equiv.Perm (Fin n) ↦ Matches π P ∧ f π = false)
              (Classical.decPred _) Finset.univ := by
            simp only [mem_filter, mem_univ, true_and]
            exact ⟨hπ'P, hπ'0⟩
          have hle_succ : bsAtUnder f P π' ≤ k + 1 :=
            (Finset.le_sup (f := bsAtUnder f P) hπ'mem).trans hP
          have hQrow' : ∀ i ∈ S, ∀ ρ, Matches ρ Q → (i, ρ i) ∈ Q := by
            intro i hiS ρ hρQ
            have hmemQ : (i, π i) ∈ Q :=
              mem_union_left _ (mem_union_right _
                (mem_image.mpr ⟨i, by simpa [rowList] using hiS, rfl⟩))
            rw [hρQ (i, π i) hmemQ]
            exact hmemQ
          have hQcol' : ∀ i ∈ S, ∀ ρ, Matches ρ Q → (ρ.symm (w i), w i) ∈ Q := by
            intro i hiS ρ hρQ
            have hmemQ : (π.symm (w i), w i) ∈ Q := by
              refine mem_union_right _ (mem_image.mpr ⟨w i, ?_, rfl⟩)
              simp only [colList, List.mem_toFinset, List.mem_map]
              exact ⟨i, by simpa [rowList] using hiS, rfl⟩
            have hρj : ρ (π.symm (w i)) = w i := hρQ (π.symm (w i), w i) hmemQ
            have hsym : ρ.symm (w i) = π.symm (w i) := by
              conv_lhs => rw [← hρj]
              exact Equiv.symm_apply_apply ρ _
            rw [hsym]
            exact hmemQ
          have hdrop := bsAtUnder_lt_after_query f P w hwP hw1 S
            (fun σ hσP hσS ↦ hS₀cert σ fun i hiS₀ ↦ by
              by_cases hiP : i ∈ P.image Prod.fst
              · obtain ⟨x, hxP, rfl⟩ := mem_image.mp hiP
                rw [hσP x hxP, hwP x hxP]
              · exact hσS i (mem_sdiff.mpr ⟨hiS₀, hiP⟩))
            hSdisj Q hPQ hQrow' hQcol' π' hπ'Q hπ'0
          omega
        simp only [cont, hQbs, ↓reduceDIte]
        exact (ih Q hQbs).choose_spec.1 π hπQ
      · have h1 := queryRowList_depth rowList P (fun Q₁ ↦ queryColList colList Q₁ cont)
          (d := colList.length + 2 * k * permCertificateComplexityOn f true)
          (fun Q₁ ↦ queryColList_depth colList Q₁ cont hcont_depth)
        rw [hrowLen, hcolLen] at h1
        have : S.card + (S.card + 2 * k * permCertificateComplexityOn f true) ≤
            2 * (k + 1) * permCertificateComplexityOn f true := by
          have := hScard
          linarith
        exact h1.trans this
    · push Not at h1
      refine ⟨.leaf false, fun π hπP ↦ ?_, by simp⟩
      simp only [PermDecisionTree.eval_leaf]
      cases h : f π
      · rfl
      · exact absurd h (h1 π hπP)

/-- **Beals–Buhrman–Cleve–Mosca–de Wolf decision tree bound on `S_n`**:
`D(f) ≤ 2 bs_0(f) C_1(f)`. -/
theorem permDecisionTreeComplexity_le_two_mul_bsOn_mul_certOn {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) :
    permDecisionTreeComplexity f ≤
      2 * permBlockSensitivityOn f false * permCertificateComplexityOn f true := by
  classical
  have hle : bsOnUnder f ∅ false ≤ permBlockSensitivityOn f false := by
    refine Finset.sup_le fun π hπ ↦ ?_
    simp only [mem_filter, mem_univ, true_and] at hπ
    have h1 : bsAtUnder f ∅ π ≤ permBlockSensitivityAt f π := by
      refine Finset.sup_le fun F hF ↦ ?_
      simp only [bsFamsUnder, mem_filter, mem_univ, true_and] at hF
      have hF' : F ∈ permSensitiveBlockFamilies f π := by
        rw [mem_permSensitiveBlockFamilies]
        exact ⟨fun B hB ↦ (hF.1 B hB).1, hF.2⟩
      exact Finset.le_sup (f := Finset.card) hF'
    exact h1.trans (permBlockSensitivityAt_le_on f hπ.2)
  obtain ⟨t, ht, hdepth⟩ := exists_tree_under f (permBlockSensitivityOn f false) ∅ hle
  exact permDecisionTreeComplexity_le t (fun π ↦ ht π fun _ hx ↦ absurd hx (notMem_empty _))
    hdepth

/-- Corollary: `D(f) ≤ 2 bs(f) C(f)`. -/
theorem permDecisionTreeComplexity_le_two_mul_bs_mul_cert {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) :
    permDecisionTreeComplexity f ≤ 2 * permBlockSensitivity f * permCertificateComplexity f := by
  have h1 := permDecisionTreeComplexity_le_two_mul_bsOn_mul_certOn f
  have h2 := permBlockSensitivityOn_le f false
  have h3 := permCertificateComplexityOn_le f true
  exact h1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 h2) h3)

/-- Corollary: `D(f) ≤ 6 bs(f)³`. -/
theorem permDecisionTreeComplexity_le_six_mul_bs_cube {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) :
    permDecisionTreeComplexity f ≤ 6 * permBlockSensitivity f ^ 3 := by
  have h1 := permDecisionTreeComplexity_le_two_mul_bs_mul_cert f
  have h2 := permCertificateComplexity_le_three_mul_bs_sq f
  have h3 : 2 * permBlockSensitivity f * permCertificateComplexity f ≤
      2 * permBlockSensitivity f * (3 * permBlockSensitivity f ^ 2) :=
    Nat.mul_le_mul_left _ h2
  exact h1.trans (h3.trans_eq (by ring))

end Papers.lipics_itcs_2021_87
