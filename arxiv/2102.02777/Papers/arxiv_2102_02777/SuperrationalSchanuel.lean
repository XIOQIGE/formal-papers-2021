module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph L. Childress, "Recursive Prime
   Factorizations: Dyck Words as Numbers", arXiv:2102.02777 (v4),
   https://arxiv.org/abs/2102.02777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Transcendental.ExponentialMatrix.Defs
public import Papers.arxiv_2102_02777.Superrationals

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.NumberTheory.Real.Irrational
import Papers.arxiv_2102_02777.SchanuelTowerEngine

/-!
# Conditional Superrational Results under Schanuel's Conjecture

Formalization of the conditional superrational theorems in Childress,
*Recursive Prime Factorizations: Dyck Words as Numbers* (`arXiv:2102.02777v4`), under an explicit
`(hS : Complex.SchanuelConjecture)` hypothesis and standard Lean axioms.

## Main declarations

* `two_rpow_one_add_sqrt_two_notMem_range_rpfRealEval`, `range_rpfRealEval_ssubset_superrational`:
  assuming `Complex.SchanuelConjecture`, `2 ^ (1 + √2) ∈ 𝕊` does not lie in
  `Set.range rpfRealEval`, separating `Set.range rpfRealEval` strictly from `superrational`.
* `not_exists_quasiminimal_superrational_eval_extending_rpfRealEval`,
  `not_exists_dyckComplete_superrational_eval_extending_rpfRealEval`,
  `not_exists_superrational_right_inv_rpfRealEval`,
  `superrational_interpretations_nonvacuous`: conditional refutations of surjectivity onto `𝕊` in
  `def:Nonsurjective_Superrational_Spelling`, `def:SuperrationalSpellingFunction`,
  `def:StdMinimalRPFSuperrationalInterpretation`, and
  `def:StdDyckCompleteRationalInterpretation`, plus unconditional non-vacuity witness.
* `rpfRealEval_injOn_stdQuasiMinRPFLang`, `stdMinimalSuperratRangeInterp`,
  `stdQuasiMinRPFLang_isQuasiminimal`, `sqrtPrimeDyckRegex_map_matches_eq_sqrt_prime`:
  assuming `Complex.SchanuelConjecture`, injectivity of `rpfRealEval` on `stdQuasiMinRPFLang`, the
  resulting minimal interpretation onto `Set.range rpfRealEval`, quasiminimality of
  `stdQuasiMinRPFLang`, and exact characterization of the square-roots-of-primes regex.
-/

public section

namespace Papers.arxiv_2102_02777

/-! ### Evaluation subwords and prime-exponent representation -/

private lemma mem_dyckChunks_of_mem_basePart {w c : DyckWord}
    (hc : c ∈ dyckChunks (rpfRatBasePart w)) : c ∈ dyckChunks w := by
  rw [dyckChunks_rpfRatBasePart] at hc; exact List.mem_of_mem_take hc

private lemma semilength_chunk_insidePart_lt {w : DyckWord}
    (i : Fin (dyckChunks (rpfRatBasePart w)).length) :
    (dyckChunks (rpfRatBasePart w))[i].insidePart.semilength < w.semilength := by
  have hmem := mem_dyckChunks_of_mem_basePart (List.getElem_mem i.2)
  exact lt_of_lt_of_le (DyckWord.semilength_insidePart_lt (mem_dyckChunks_ne_zero hmem))
    (by simpa [dyckChunks_sum w] using semilength_mem_sum_le_of_mem hmem)

private lemma semilength_pos_of_ne_zero {w : DyckWord} (hw : w ≠ 0) : 0 < w.semilength := by
  by_contra h0
  have hlen : 2 * w.semilength = w.toList.length := DyckWord.two_mul_semilength_eq_length
  rw [show w.semilength = 0 by omega, mul_zero] at hlen
  exact hw (DyckWord.toList_eq_nil.mp (List.eq_nil_of_length_eq_zero hlen.symm))

private lemma rpfRealEval_pos_or_neg {w : DyckWord} (hw : w ≠ 0) :
    (Even (trailingEmptyCount w) → 0 < rpfRealEval w) ∧
    (Odd (trailingEmptyCount w) → rpfRealEval w < 0) := by
  have hprod_pos : 0 < ∏ i : Fin (dyckChunks (rpfRatBasePart w)).length,
      (Nat.nth Nat.Prime i.1 : ℝ) ^
        rpfRealEval ((dyckChunks (rpfRatBasePart w))[i].insidePart) :=
    Finset.prod_pos fun i _ ↦
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.prime_nth_prime i.1).pos) _
  exact ⟨fun hev ↦ by rw [rpfRealEval_of_ne_zero hw, hev.neg_one_pow, one_mul]; exact hprod_pos,
    fun hodd ↦ by rw [rpfRealEval_of_ne_zero hw, hodd.neg_one_pow, neg_one_mul]; linarith⟩

private def evalSubwords (w : DyckWord) : Finset DyckWord :=
  if _ : w = 0 then {0}
  else
    insert w ((Finset.univ : Finset (Fin (dyckChunks (rpfRatBasePart w)).length)).biUnion
      fun i ↦ evalSubwords (dyckChunks (rpfRatBasePart w))[i].insidePart)
termination_by w.semilength
decreasing_by exact semilength_chunk_insidePart_lt i

private lemma self_mem_evalSubwords (w : DyckWord) : w ∈ evalSubwords w := by
  unfold evalSubwords
  split_ifs with hw
  · subst hw; simp
  · exact Finset.mem_insert_self w _

private lemma evalSubwords_subset_of_mem :
    ∀ k : ℕ, ∀ v : DyckWord, v.semilength = k →
      ∀ u ∈ evalSubwords v, evalSubwords u ⊆ evalSubwords v := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro v hv u hu
    rw [evalSubwords] at hu
    split_ifs at hu with hv0
    · rw [Finset.mem_singleton] at hu; subst hu; subst hv0; exact Finset.Subset.refl _
    · rcases Finset.mem_insert.mp hu with rfl | hbi
      · exact Finset.Subset.refl _
      · rcases Finset.mem_biUnion.mp hbi with ⟨i, _, hui⟩
        refine (ih _ (hv ▸ semilength_chunk_insidePart_lt i) _ rfl u hui).trans fun x hx ↦ ?_
        unfold evalSubwords; simp only [hv0, ↓reduceDIte]
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)

private lemma chunk_insidePart_mem_evalSubwords {w : DyckWord} (hw : w ≠ 0)
    (i : Fin (dyckChunks (rpfRatBasePart w)).length) :
    (dyckChunks (rpfRatBasePart w))[i].insidePart ∈ evalSubwords w := by
  rw [evalSubwords]; simp only [hw, ↓reduceDIte]
  exact Finset.mem_insert_of_mem
    (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, self_mem_evalSubwords _⟩)

private noncomputable def chunkExpFn (w : DyckWord) (p : ℕ) : ℝ :=
  if h : ∃ i : Fin (dyckChunks (rpfRatBasePart w)).length, Nat.nth Nat.Prime i.1 = p then
    rpfRealEval ((dyckChunks (rpfRatBasePart w))[h.choose].insidePart)
  else 0

private lemma chunkExpFn_nthPrime (w : DyckWord)
    (i : Fin (dyckChunks (rpfRatBasePart w)).length) :
    chunkExpFn w (Nat.nth Nat.Prime i.1) =
      rpfRealEval ((dyckChunks (rpfRatBasePart w))[i].insidePart) := by
  have hex : ∃ j : Fin (dyckChunks (rpfRatBasePart w)).length,
      Nat.nth Nat.Prime j.1 = Nat.nth Nat.Prime i.1 := ⟨i, rfl⟩
  simp only [chunkExpFn, hex, ↓reduceDIte]
  have heq : hex.choose = i :=
    Fin.ext ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective hex.choose_spec)
  simp only [heq]

private lemma prod_chunks_eq_prod_primes {S : Finset ℕ} {w : DyckWord}
    (hS_cov : ∀ i : Fin (dyckChunks (rpfRatBasePart w)).length, Nat.nth Nat.Prime i.1 ∈ S) :
    (∏ i : Fin (dyckChunks (rpfRatBasePart w)).length,
      (Nat.nth Nat.Prime i.1 : ℝ) ^
        rpfRealEval ((dyckChunks (rpfRatBasePart w))[i].insidePart)) =
      ∏ p : S, (p.1 : ℝ) ^ chunkExpFn w p.1 := by
  classical
  let cs := dyckChunks (rpfRatBasePart w)
  let f : Fin cs.length → S := fun i ↦ ⟨Nat.nth Nat.Prime i.1, hS_cov i⟩
  let T : Finset S := (Finset.univ : Finset (Fin cs.length)).image f
  have h1 : (∏ p ∈ T, (p.1 : ℝ) ^ chunkExpFn w p.1) =
      ∏ i : Fin cs.length, (Nat.nth Nat.Prime i.1 : ℝ) ^ rpfRealEval (cs[i].insidePart) := by
    rw [Finset.prod_image fun i _ j _ h ↦ Fin.ext
      ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective (congrArg Subtype.val h))]
    exact Finset.prod_congr rfl fun i _ ↦ by dsimp only [f]; rw [chunkExpFn_nthPrime w i]
  rw [← h1]
  refine Finset.prod_subset (Finset.subset_univ T) fun p _ hpT ↦ ?_
  have hnot : ¬ ∃ i : Fin cs.length, Nat.nth Nat.Prime i.1 = p.1 := fun ⟨i, hi⟩ ↦
    hpT (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, Subtype.ext hi⟩)
  simp [chunkExpFn, cs, hnot]

private def dyckAllWords (Ds : Finset DyckWord) : Finset DyckWord := Ds.biUnion evalSubwords

private noncomputable def dyckPrimes (Ds : Finset DyckWord) : Finset ℕ :=
  insert 2 (((dyckAllWords Ds).biUnion fun w ↦
    Finset.range (dyckChunks (rpfRatBasePart w)).length).image (Nat.nth Nat.Prime))

private noncomputable def dyckVals (Ds : Finset DyckWord) (n : ℕ) : Finset ℝ :=
  ((dyckAllWords Ds).filter fun w ↦ w ≠ 0 ∧ w.semilength ≤ n).image rpfRealEval

private lemma dyckPrimes_prime (Ds : Finset DyckWord) : ∀ p ∈ dyckPrimes Ds, p.Prime := fun p hp ↦
  (Finset.mem_insert.mp hp).elim (fun h ↦ h ▸ Nat.prime_two) fun hp' ↦ by
    rcases Finset.mem_image.mp hp' with ⟨i, _, rfl⟩; exact Nat.prime_nth_prime i

private lemma dyckPrimes_cov {Ds : Finset DyckWord} {w : DyckWord} (hw : w ∈ dyckAllWords Ds)
    (i : Fin (dyckChunks (rpfRatBasePart w)).length) :
    Nat.nth Nat.Prime i.1 ∈ dyckPrimes Ds :=
  Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨i.1, Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_range.mpr i.2⟩, rfl⟩)

private lemma log_prod_chunkExpFn (Ds : Finset DyckWord) (w : DyckWord) :
    Real.log (∏ p : dyckPrimes Ds, (p.1 : ℝ) ^ chunkExpFn w p.1) =
      ∑ p : dyckPrimes Ds, chunkExpFn w p.1 * Real.log (p.1 : ℝ) := by
  rw [Real.log_prod fun p _ ↦ (Real.rpow_pos_of_pos
    (Nat.cast_pos.mpr (dyckPrimes_prime Ds p.1 p.2).pos) _).ne']
  exact Finset.sum_congr rfl fun p _ ↦
    Real.log_rpow (Nat.cast_pos.mpr (dyckPrimes_prime Ds p.1 p.2).pos) _

private lemma chunkExpFn_zero_or_mem_dyckVals {Ds : Finset DyckWord} {w : DyckWord} {n : ℕ}
    (hw : w ∈ dyckAllWords Ds) (hw0 : w ≠ 0) (hle : w.semilength ≤ n + 1) (p : ℕ) :
    chunkExpFn w p = 0 ∨ chunkExpFn w p ∈ dyckVals Ds n := by
  by_cases hex : ∃ i : Fin (dyckChunks (rpfRatBasePart w)).length, Nat.nth Nat.Prime i.1 = p
  · rcases hex with ⟨i, hi⟩
    rw [← hi, chunkExpFn_nthPrime w i]
    set v := (dyckChunks (rpfRatBasePart w))[i].insidePart with hv_def
    by_cases hv0 : v = 0
    · exact Or.inl (hv0 ▸ rpfRealEval_zero)
    · right; rcases Finset.mem_biUnion.mp hw with ⟨d, hd, hwd⟩
      refine Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
        ⟨d, hd, evalSubwords_subset_of_mem d.semilength d rfl w hwd
          (chunk_insidePart_mem_evalSubwords hw0 i)⟩, hv0, ?_⟩, rfl⟩
      have hlt : v.semilength < w.semilength := hv_def ▸ semilength_chunk_insidePart_lt i
      omega
  · exact Or.inl (by simp [chunkExpFn, hex])

private lemma schanuel_for_dyckFinset (hS : Complex.SchanuelConjecture) (Ds : Finset DyckWord)
    (k : ℕ) :
    ∃ B : Finset ℝ, B ⊆ dyckVals Ds k ∧
      (∀ x ∈ dyckVals Ds k, x ∈ Submodule.span ℚ (insert (1 : ℝ) (B : Set ℝ))) ∧
      (∀ x ∈ dyckVals Ds k, (x : ℂ) ∈
        algebraicClosure (IntermediateField.adjoin ℚ
          (Set.range (fun pb : dyckPrimes Ds × B ↦ (((pb.1.1 : ℝ) ^ pb.2.1 : ℝ) : ℂ)))) ℂ) ∧
      AlgebraicIndependent ℚ
        (Sum.elim (fun p : dyckPrimes Ds ↦ (Real.log (p.1 : ℝ) : ℂ))
          (fun pb : dyckPrimes Ds × B ↦ (((pb.1.1 : ℝ) ^ pb.2.1 : ℝ) : ℂ))) := by
  classical
  have hW0 : dyckVals Ds 0 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun _ hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨w, hw, _⟩
    rcases Finset.mem_filter.mp hw with ⟨_, hw0, hle⟩
    have := semilength_pos_of_ne_zero hw0; omega
  have hW_mono : ∀ n, dyckVals Ds n ⊆ dyckVals Ds (n + 1) := fun n _ hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
    rcases Finset.mem_filter.mp hw with ⟨ha, hw0, hle⟩
    exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨ha, hw0, by omega⟩, rfl⟩
  have hW_step : ∀ n, ∀ x ∈ dyckVals Ds (n + 1),
      ∃ (sgn : ℝ) (u : dyckPrimes Ds → ℝ), (sgn = 1 ∨ sgn = -1) ∧
        (∀ p : dyckPrimes Ds, u p = 0 ∨ u p ∈ dyckVals Ds n) ∧
        x = sgn * ∏ p : dyckPrimes Ds, (p.1 : ℝ) ^ (u p) := fun n _ hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
    rcases Finset.mem_filter.mp hw with ⟨hwall, hw0, hle⟩
    exact ⟨(-1 : ℝ) ^ trailingEmptyCount w, fun p ↦ chunkExpFn w p.1,
      (Nat.even_or_odd _).imp Even.neg_one_pow Odd.neg_one_pow,
      fun p ↦ chunkExpFn_zero_or_mem_dyckVals hwall hw0 hle p.1,
      by rw [rpfRealEval_of_ne_zero hw0, prod_chunks_eq_prod_primes (dyckPrimes_cov hwall)]⟩
  rcases schanuel_tower_ind hS (dyckPrimes_prime Ds) (dyckVals Ds) hW0 hW_mono hW_step k with
    ⟨B, hBW, _, hspanB, hindB⟩
  refine ⟨B, hBW, hspanB, fun x hx ↦ ?_, hindB⟩
  cases k with
  | zero => simp [hW0] at hx
  | succ m =>
    rcases hW_step m x hx with ⟨sgn, u, hsgn, hu, rfl⟩
    exact prod_step_mem_algebraicClosure (dyckPrimes_prime Ds) hsgn fun p ↦
      (hu p).elim (fun h ↦ h ▸ zero_mem _) (fun h ↦ hspanB _ (hW_mono m h))

/-! ### Conditional non-membership of `2 ^ (1 + √2)` in `Set.range rpfRealEval` -/

private lemma one_add_sqrt_two_pow_rep :
    ∀ D : ℕ, 1 ≤ D →
      ∃ a b : ℕ, 1 ≤ b ∧
        (1 + Real.sqrt 2) ^ D = (a : ℝ) + (b : ℝ) * Real.sqrt 2 ∧
        ((a : ℤ) ^ 2 - 2 * (b : ℤ) ^ 2 = (-1 : ℤ) ^ D) := by
  intro D hD; induction D with
  | zero => omega
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · exact ⟨1, 1, le_rfl, by simp, by norm_num⟩
    · rcases ih (by omega) with ⟨a, b, hb, hpow, hnorm⟩
      refine ⟨a + 2 * b, a + b, by omega, ?_, ?_⟩
      · rw [pow_succ, hpow]; have hsq := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
        push_cast; nlinarith [hsq]
      · push_cast; rw [pow_succ]; linear_combination -hnorm

private lemma one_add_sqrt_two_notMem_range_rpfRealEval (hS : Complex.SchanuelConjecture) :
    1 + Real.sqrt 2 ∉ Set.range rpfRealEval := by
  classical
  rintro ⟨u, hu⟩
  have hpos : (0 : ℝ) < 1 + Real.sqrt 2 := by positivity
  have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, rpfRealEval_zero] at hu; linarith
  have hev : Even (trailingEmptyCount u) := (Nat.even_or_odd _).resolve_right fun h ↦ by
    have := (rpfRealEval_pos_or_neg hu0).2 h; linarith
  have hu_all : u ∈ dyckAllWords {u} :=
    Finset.mem_biUnion.mpr ⟨u, Finset.mem_singleton_self u, self_mem_evalSubwords u⟩
  have hprod_S : ∏ p : dyckPrimes {u}, (p.1 : ℝ) ^ chunkExpFn u p.1 = 1 + Real.sqrt 2 := by
    rw [← prod_chunks_eq_prod_primes (dyckPrimes_cov hu_all)]
    have h1 := rpfRealEval_of_ne_zero hu0; rw [hev.neg_one_pow, one_mul] at h1
    exact h1.symm.trans hu
  rcases schanuel_for_dyckFinset hS {u} (u.semilength - 1) with ⟨B, _, hspanB, _, hindB⟩
  have hf_span : ∀ p : dyckPrimes {u},
      chunkExpFn u p.1 ∈ Submodule.span ℚ (insert (1 : ℝ) (B : Set ℝ)) := fun p ↦
    (chunkExpFn_zero_or_mem_dyckVals hu_all hu0
      (by have := semilength_pos_of_ne_zero hu0; omega) p.1).elim
      (fun h ↦ h ▸ zero_mem _) (hspanB _)
  choose q₀ q hq_eq using fun p ↦ mem_span_insert_one_iff.mp (hf_span p)
  obtain ⟨D, m, hD_pos, hm⟩ := exists_common_den_mul
    (Sum.elim q₀ (Function.uncurry q) : dyckPrimes {u} ⊕ (dyckPrimes {u} × B) → ℚ)
  set Q : ℚ := ∏ p : dyckPrimes {u}, (p.1 : ℚ) ^ (m (Sum.inl p))
  have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ ↦
    zpow_ne_zero _ (Nat.cast_ne_zero.mpr (dyckPrimes_prime {u} p.1 p.2).ne_zero)
  have hpowD_real :
      (1 + Real.sqrt 2) ^ D =
        (Q : ℝ) * ∏ pb : dyckPrimes {u} × B, ((pb.1.1 : ℝ) ^ pb.2.1) ^ (m (Sum.inr pb)) := by
    rw [← hprod_S, ← Finset.prod_pow]
    have hfactor : ∀ p : dyckPrimes {u}, ((p.1 : ℝ) ^ chunkExpFn u p.1) ^ D =
        (p.1 : ℝ) ^ (m (Sum.inl p)) * ∏ b : B, ((p.1 : ℝ) ^ b.1) ^ (m (Sum.inr (p, b))) :=
      fun p ↦ by
        rw [hq_eq p]
        exact rpow_pow_den_eq (Nat.cast_pos.mpr (dyckPrimes_prime {u} p.1 p.2).pos)
          (hm (Sum.inl p)) (fun b ↦ hm (Sum.inr (p, b)))
    simp_rw [hfactor]; rw [Finset.prod_mul_distrib, Fintype.prod_prod_type]; congr 1; simp [Q]
  rcases one_add_sqrt_two_pow_rep D hD_pos with ⟨a, b, hb_pos, hpow_ab, hnorm_ab⟩
  by_cases hall_zero : ∀ pb : dyckPrimes {u} × B, m (Sum.inr pb) = 0
  · have hQ_eq : (a : ℝ) + (b : ℝ) * Real.sqrt 2 = (Q : ℝ) := by
      rw [← hpow_ab]; simpa [hall_zero] using hpowD_real
    exact irrational_sqrt_two ⟨(Q - (a : ℚ)) / (b : ℚ), by
      push_cast; rw [div_eq_iff (Nat.cast_ne_zero.mpr (by omega))]; linarith⟩
  · push Not at hall_zero; rcases hall_zero with ⟨pb₀, hpb₀⟩
    let Y : dyckPrimes {u} × B → ℂ := fun pb ↦ (((pb.1.1 : ℝ) ^ pb.2.1 : ℝ) : ℂ)
    let posFn : dyckPrimes {u} × B → ℕ := fun pb ↦ (m (Sum.inr pb)).toNat
    let negFn : dyckPrimes {u} × B → ℕ := fun pb ↦ (-m (Sum.inr pb)).toNat
    have hpos_neg (pb : dyckPrimes {u} × B) :
        (posFn pb : ℤ) - (negFn pb : ℤ) = m (Sum.inr pb) := by dsimp [posFn, negFn]; omega
    let dPos : (dyckPrimes {u} × B) →₀ ℕ := Finsupp.equivFunOnFinite.symm posFn
    let dNeg : (dyckPrimes {u} × B) →₀ ℕ := Finsupp.equivFunOnFinite.symm negFn
    have hne_at : posFn pb₀ ≠ negFn pb₀ := by have := hpos_neg pb₀; omega
    have hne1 : 2 • dPos ≠ dPos + dNeg := fun h ↦ by
      have h1 := congrArg (fun f : (dyckPrimes {u} × B) →₀ ℕ ↦ f pb₀) h; simp [dPos, dNeg] at h1
      omega
    have hne2 : 2 • dPos ≠ 2 • dNeg := fun h ↦ by
      have h1 := congrArg (fun f : (dyckPrimes {u} × B) →₀ ℕ ↦ f pb₀) h; simp [dPos, dNeg] at h1
      omega
    let P : MvPolynomial (dyckPrimes {u} × B) ℚ :=
      MvPolynomial.monomial (2 • dPos) (Q ^ 2) -
        MvPolynomial.monomial (dPos + dNeg) (2 * (a : ℚ) * Q) +
        MvPolynomial.monomial (2 • dNeg) ((-1 : ℚ) ^ D)
    have hP_ne : P ≠ 0 := fun hP0 ↦ by
      have hc := congrArg (MvPolynomial.coeffAddMonoidHom (2 • dPos)) hP0
      simp only [P, map_add, map_sub, map_zero, MvPolynomial.coeffAddMonoidHom_apply,
        MvPolynomial.coeff_monomial, ↓reduceIte, hne1.symm, hne2.symm, sub_zero, add_zero] at hc
      exact pow_ne_zero 2 hQ_ne hc
    let α : ℂ := ((1 + Real.sqrt 2 : ℝ) : ℂ) ^ D
    let U : ℂ := ∏ pb : dyckPrimes {u} × B, Y pb ^ posFn pb
    let V : ℂ := ∏ pb : dyckPrimes {u} × B, Y pb ^ negFn pb
    have hαV : α * V = (Q : ℂ) * U := by
      have hα_eq : α = (Q : ℂ) * ∏ pb : dyckPrimes {u} × B, Y pb ^ (m (Sum.inr pb)) := by
        simpa [α, Y] using congrArg (fun r : ℝ ↦ (r : ℂ)) hpowD_real
      rw [hα_eq, mul_assoc]; congr 1; dsimp only [U, V]; rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun pb _ ↦ ?_
      have hY_ne : Y pb ≠ 0 := Complex.ofReal_ne_zero.mpr
        (Real.rpow_pos_of_pos
          (Nat.cast_pos.mpr (dyckPrimes_prime {u} pb.1.1 pb.1.2).pos) pb.2.1).ne'
      rw [← zpow_natCast (Y pb) (negFn pb), ← zpow_add₀ hY_ne,
        show m (Sum.inr pb) + (negFn pb : ℤ) = (posFn pb : ℤ) by have := hpos_neg pb; omega,
        zpow_natCast]
    have hquad : α ^ 2 - 2 * (a : ℂ) * α + (-1 : ℂ) ^ D = 0 := by
      have hα_ab : α = (a : ℂ) + (b : ℂ) * (Real.sqrt 2 : ℂ) := by
        simpa [α] using congrArg (fun r : ℝ ↦ (r : ℂ)) hpow_ab
      have hsqC : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hnormC : (a : ℂ) ^ 2 - 2 * (b : ℂ) ^ 2 = (-1 : ℂ) ^ D := by
        simpa using congrArg (fun z : ℤ ↦ (z : ℂ)) hnorm_ab
      rw [hα_ab]; linear_combination (b : ℂ) ^ 2 * hsqC - hnormC
    have haeval_mon : ∀ (d : (dyckPrimes {u} × B) →₀ ℕ) (c : ℚ),
        MvPolynomial.aeval Y (MvPolynomial.monomial d c) =
          (c : ℂ) * ∏ pb : dyckPrimes {u} × B, Y pb ^ d pb := fun d c ↦ by
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]; rfl
    have hP_eval : MvPolynomial.aeval Y P = 0 := by
      dsimp only [P]; rw [map_add, map_sub, haeval_mon, haeval_mon, haeval_mon]
      rw [show (∏ pb : dyckPrimes {u} × B, Y pb ^ (2 • dPos) pb) = U ^ 2 by
          dsimp only [U]; rw [← Finset.prod_pow]
          exact Finset.prod_congr rfl fun pb _ ↦ by simp [dPos, pow_mul, pow_right_comm],
        show (∏ pb : dyckPrimes {u} × B, Y pb ^ (dPos + dNeg) pb) = U * V by
          dsimp only [U, V]; rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun pb _ ↦ by simp [dPos, dNeg, pow_add],
        show (∏ pb : dyckPrimes {u} × B, Y pb ^ (2 • dNeg) pb) = V ^ 2 by
          dsimp only [V]; rw [← Finset.prod_pow]
          exact Finset.prod_congr rfl fun pb _ ↦ by simp [dNeg, pow_mul, pow_right_comm]]
      push_cast
      linear_combination (-(α * V + (Q : ℂ) * U) + 2 * (a : ℂ) * V) * hαV + V ^ 2 * hquad
    exact hP_ne (algebraicIndependent_iff.mp (hindB.comp Sum.inr Sum.inr_injective) P hP_eval)

/-- Assuming Schanuel's conjecture, `2 ^ (1 + √2)` does not lie in the range of `rpfRealEval`. -/
theorem two_rpow_one_add_sqrt_two_notMem_range_rpfRealEval (hS : Complex.SchanuelConjecture) :
    (2 : ℝ) ^ (1 + Real.sqrt 2) ∉ Set.range rpfRealEval := by
  classical
  rintro ⟨d, hd⟩
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (1 + Real.sqrt 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hd0 : d ≠ 0 := fun h0 ↦ by rw [h0, rpfRealEval_zero] at hd; linarith
  have hev : Even (trailingEmptyCount d) := (Nat.even_or_odd _).resolve_right fun h ↦ by
    have := (rpfRealEval_pos_or_neg hd0).2 h; linarith
  have hd_all : d ∈ dyckAllWords {d} :=
    Finset.mem_biUnion.mpr ⟨d, Finset.mem_singleton_self d, self_mem_evalSubwords d⟩
  have h2S : 2 ∈ dyckPrimes {d} := Finset.mem_insert_self 2 _
  have hprod_S : ∏ p : dyckPrimes {d}, (p.1 : ℝ) ^ chunkExpFn d p.1 =
      (2 : ℝ) ^ (1 + Real.sqrt 2) := by
    rw [← prod_chunks_eq_prod_primes (dyckPrimes_cov hd_all)]
    have h1 := rpfRealEval_of_ne_zero hd0; rw [hev.neg_one_pow, one_mul] at h1
    exact h1.symm.trans hd
  rcases schanuel_for_dyckFinset hS {d} d.semilength with ⟨B, _, _, hW_alg, hindB⟩
  let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ
    (Set.range (fun pb : dyckPrimes {d} × B ↦ (((pb.1.1 : ℝ) ^ pb.2.1 : ℝ) : ℂ)))
  let coeff : dyckPrimes {d} → ℝ :=
    fun p ↦ chunkExpFn d p.1 - if p.1 = 2 then 1 + Real.sqrt 2 else 0
  have hsum_log : ∑ p : dyckPrimes {d}, coeff p * Real.log (p.1 : ℝ) = 0 := by
    have hlog := congrArg Real.log hprod_S
    rw [log_prod_chunkExpFn, Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
    have h2t : ∑ p : dyckPrimes {d},
        (if p.1 = 2 then 1 + Real.sqrt 2 else 0) * Real.log (p.1 : ℝ) =
          (1 + Real.sqrt 2) * Real.log 2 := by
      simp_rw [show ∀ p : dyckPrimes {d},
          (if p.1 = 2 then 1 + Real.sqrt 2 else 0) * Real.log (p.1 : ℝ) =
            if p = ⟨2, h2S⟩ then (1 + Real.sqrt 2) * Real.log 2 else 0 from fun p ↦ by
        by_cases hp2 : p.1 = 2
        · have hpe : p = ⟨2, h2S⟩ := Subtype.ext hp2; subst hpe; simp
        · simp [hp2, show p ≠ ⟨2, h2S⟩ from fun h ↦ hp2 (congrArg Subtype.val h)]]
      simp
    simp only [coeff, sub_mul, Finset.sum_sub_distrib, h2t, hlog, sub_self]
  have hsqrt2_alg : ((Real.sqrt 2 : ℝ) : ℂ) ∈ algebraicClosure L ℂ := by
    rw [mem_algebraicClosure_iff]; refine IsAlgebraic.of_pow (by norm_num : 0 < 2) ?_
    rw [show ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = (2 : ℂ) by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num]
    exact isAlgebraic_algebraMap (⟨(2 : ℂ), by exact_mod_cast L.algebraMap_mem (2 : ℚ)⟩ : L)
  have hcoeff_alg : ∀ p : dyckPrimes {d}, (coeff p : ℂ) ∈ algebraicClosure L ℂ := fun p ↦ by
    have he := (chunkExpFn_zero_or_mem_dyckVals hd_all hd0 (Nat.le_succ _) p.1).elim
      (fun h ↦ h ▸ zero_mem _) (hW_alg _)
    have hr : ((if p.1 = 2 then 1 + Real.sqrt 2 else 0 : ℝ) : ℂ) ∈ algebraicClosure L ℂ := by
      split_ifs
      · simpa using add_mem (one_mem (algebraicClosure L ℂ)) hsqrt2_alg
      · simp
    simpa [coeff] using sub_mem he hr
  have hc2 : coeff ⟨2, h2S⟩ = 0 := Complex.ofReal_injective <| by
    simpa using eq_zero_of_sum_mul_eq_zero_of_algebraicIndependent hindB hcoeff_alg
      (by simpa using congrArg (fun r : ℝ ↦ (r : ℂ)) hsum_log) ⟨2, h2S⟩
  have hcs_pos : 0 < (dyckChunks (rpfRatBasePart d)).length :=
    List.length_pos_iff.mpr (by simpa using (rpfRatBasePart_add_trailing hd0).1)
  have hu_eq : rpfRealEval ((dyckChunks (rpfRatBasePart d))[0]'hcs_pos).insidePart =
      1 + Real.sqrt 2 := by
    simp only [coeff, ↓reduceIte, sub_eq_zero] at hc2
    have h0 := chunkExpFn_nthPrime d ⟨0, hcs_pos⟩
    rw [Nat.nth_prime_zero_eq_two] at h0; exact h0.symm.trans hc2
  exact one_add_sqrt_two_notMem_range_rpfRealEval hS ⟨_, hu_eq⟩

/-! ### Conditional injectivity of `rpfRealEval` on `stdQuasiMinRPFLang` -/

private lemma last_chunk_insidePart_ne_zero {w : DyckWord} (hw : w ≠ 0)
    (hge : 2 ≤ (dyckChunks (rpfRatBasePart w)).length) :
    ((dyckChunks (rpfRatBasePart w))[(dyckChunks (rpfRatBasePart w)).length -
      1]'(by omega)).insidePart ≠ 0 := by
  rcases trailingEmptyCount_split w with ⟨k, rfl, _⟩ | ⟨u, hu, hlast, hw_eq⟩
  · rcases k with _ | k
    · exact absurd contiguousEmptyPairs_zero hw
    · rw [rpfRatBasePart_contiguousEmptyPairs_succ] at hge; simp at hge
  · have hbase : rpfRatBasePart w = u := by
      conv_lhs => rw [hw_eq]; exact rpfRatBasePart_add_contiguousEmptyPairs hu hlast _
    have hgl : (dyckChunks (rpfRatBasePart w)).getLast (by rw [hbase]; simpa using hu) ≠
        emptyPair := by simpa [hbase] using hlast
    rw [List.getLast_eq_getElem] at hgl
    intro h0; apply hgl
    conv_lhs => rw [chunk_eq_insidePart_nest (List.getElem_mem _), h0, ← emptyPair_def]

private lemma not_chunks_length_lt_of_chunkExpFn_eq {Ds : Finset DyckWord} {d₁ d₂ : DyckWord}
    (hd₂ : d₂ ≠ 0) (hd₂_all : d₂ ∈ dyckAllWords Ds)
    (hpos₁ : 1 ≤ (dyckChunks (rpfRatBasePart d₁)).length)
    (hfn : ∀ p : dyckPrimes Ds, chunkExpFn d₁ p.1 = chunkExpFn d₂ p.1)
    (hlt : (dyckChunks (rpfRatBasePart d₁)).length < (dyckChunks (rpfRatBasePart d₂)).length) :
    False := by
  set cs₁ := dyckChunks (rpfRatBasePart d₁); set cs₂ := dyckChunks (rpfRatBasePart d₂)
  have hge2 : 2 ≤ cs₂.length := by omega
  let j : Fin cs₂.length := ⟨cs₂.length - 1, by omega⟩
  let p : dyckPrimes Ds := ⟨Nat.nth Nat.Prime j.1, dyckPrimes_cov hd₂_all j⟩
  have hnot : ¬ ∃ i : Fin cs₁.length, Nat.nth Nat.Prime i.1 = p.1 := fun ⟨i, hi⟩ ↦ by
    have hij := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective hi
    have hj : j.1 = cs₂.length - 1 := rfl
    omega
  have he0 : rpfRealEval (cs₂[j].insidePart) = 0 := by
    rw [← chunkExpFn_nthPrime d₂ j, ← hfn p]; simp [chunkExpFn, cs₁, hnot]
  exact last_chunk_insidePart_ne_zero hd₂ hge2 ((rpfRealEval_eq_zero_iff _).mp he0)

/-- Assuming Schanuel's conjecture, `rpfRealEval` is injective on `stdQuasiMinRPFLang`. -/
theorem rpfRealEval_injOn_stdQuasiMinRPFLang (hS : Complex.SchanuelConjecture) :
    Set.InjOn rpfRealEval { d : DyckWord | d.toList ∈ stdQuasiMinRPFLang } := by
  classical
  have aux : ∀ n : ℕ, ∀ d₁ d₂ : DyckWord,
      d₁.semilength + d₂.semilength = n →
      d₁.toList ∈ stdQuasiMinRPFLang → d₂.toList ∈ stdQuasiMinRPFLang →
      rpfRealEval d₁ = rpfRealEval d₂ → d₁ = d₂ := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro d₁ d₂ hlen hq₁ hq₂ heval
      by_cases hd₁ : d₁ = 0
      · subst hd₁; rw [rpfRealEval_zero] at heval
        exact ((rpfRealEval_eq_zero_iff d₂).mp heval.symm).symm
      by_cases hd₂ : d₂ = 0
      · subst hd₂; rw [rpfRealEval_zero] at heval; exact (rpfRealEval_eq_zero_iff d₁).mp heval
      have hch₁ := (toList_mem_stdQuasiMinRPFLang_iff_chunks d₁).mp hq₁
      have hch₂ := (toList_mem_stdQuasiMinRPFLang_iff_chunks d₂).mp hq₂
      have htec_eq : trailingEmptyCount d₁ = trailingEmptyCount d₂ := by
        rcases (by omega : trailingEmptyCount d₁ = 0 ∨ trailingEmptyCount d₁ = 1) with h1 | h1 <;>
        rcases (by omega : trailingEmptyCount d₂ = 0 ∨ trailingEmptyCount d₂ = 1) with h2 | h2
        · omega
        · have := (rpfRealEval_pos_or_neg hd₁).1 (h1 ▸ Even.zero)
          have := (rpfRealEval_pos_or_neg hd₂).2 (h2 ▸ odd_one); linarith
        · have := (rpfRealEval_pos_or_neg hd₁).2 (h1 ▸ odd_one)
          have := (rpfRealEval_pos_or_neg hd₂).1 (h2 ▸ Even.zero); linarith
        · omega
      have hd₁_all : d₁ ∈ dyckAllWords {d₁, d₂} :=
        Finset.mem_biUnion.mpr ⟨d₁, by simp, self_mem_evalSubwords d₁⟩
      have hd₂_all : d₂ ∈ dyckAllWords {d₁, d₂} :=
        Finset.mem_biUnion.mpr ⟨d₂, by simp, self_mem_evalSubwords d₂⟩
      have hprod_S : (∏ p : dyckPrimes {d₁, d₂}, (p.1 : ℝ) ^ chunkExpFn d₁ p.1) =
          ∏ p : dyckPrimes {d₁, d₂}, (p.1 : ℝ) ^ chunkExpFn d₂ p.1 := by
        rw [← prod_chunks_eq_prod_primes (dyckPrimes_cov hd₁_all),
          ← prod_chunks_eq_prod_primes (dyckPrimes_cov hd₂_all)]
        rw [rpfRealEval_of_ne_zero hd₁, rpfRealEval_of_ne_zero hd₂, htec_eq] at heval
        exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) heval
      rcases schanuel_for_dyckFinset hS {d₁, d₂} (max d₁.semilength d₂.semilength) with
        ⟨B, _, _, hW_alg, hindB⟩
      let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ
        (Set.range (fun pb : dyckPrimes {d₁, d₂} × B ↦ (((pb.1.1 : ℝ) ^ pb.2.1 : ℝ) : ℂ)))
      have hsum_diff : ∑ p : dyckPrimes {d₁, d₂},
          (chunkExpFn d₁ p.1 - chunkExpFn d₂ p.1) * Real.log (p.1 : ℝ) = 0 := by
        have hlog := congrArg Real.log hprod_S
        rw [log_prod_chunkExpFn, log_prod_chunkExpFn] at hlog
        simp only [sub_mul, Finset.sum_sub_distrib, hlog, sub_self]
      have hdiff_alg : ∀ p : dyckPrimes {d₁, d₂},
          ((chunkExpFn d₁ p.1 - chunkExpFn d₂ p.1 : ℝ) : ℂ) ∈ algebraicClosure L ℂ := fun p ↦ by
        simpa using sub_mem
          ((chunkExpFn_zero_or_mem_dyckVals hd₁_all hd₁ (by omega) p.1).elim
            (fun h ↦ h ▸ zero_mem _) (hW_alg _))
          ((chunkExpFn_zero_or_mem_dyckVals hd₂_all hd₂ (by omega) p.1).elim
            (fun h ↦ h ▸ zero_mem _) (hW_alg _))
      have hfn_eq : ∀ p : dyckPrimes {d₁, d₂}, chunkExpFn d₁ p.1 = chunkExpFn d₂ p.1 := fun p ↦ by
        have h0 : chunkExpFn d₁ p.1 - chunkExpFn d₂ p.1 = 0 := Complex.ofReal_injective <| by
          simpa using eq_zero_of_sum_mul_eq_zero_of_algebraicIndependent hindB hdiff_alg
            (by simpa using congrArg (fun r : ℝ ↦ (r : ℂ)) hsum_diff) p
        linarith
      set cs₁ := dyckChunks (rpfRatBasePart d₁) with hcs₁_def
      set cs₂ := dyckChunks (rpfRatBasePart d₂) with hcs₂_def
      have hcs₁_pos : 1 ≤ cs₁.length :=
        List.length_pos_iff.mpr (by simpa [cs₁] using (rpfRatBasePart_add_trailing hd₁).1)
      have hcs₂_pos : 1 ≤ cs₂.length :=
        List.length_pos_iff.mpr (by simpa [cs₂] using (rpfRatBasePart_add_trailing hd₂).1)
      have hlen_eq : cs₁.length = cs₂.length := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact not_chunks_length_lt_of_chunkExpFn_eq hd₂ hd₂_all hcs₁_pos hfn_eq hlt
        · exact not_chunks_length_lt_of_chunkExpFn_eq hd₁ hd₁_all hcs₂_pos
            (fun p ↦ (hfn_eq p).symm) hgt
      have hcs_eq : cs₁ = cs₂ := List.ext_getElem hlen_eq fun i hi₁ hi₂ ↦ by
        have hlt₁ : cs₁[i].insidePart.semilength < d₁.semilength :=
          semilength_chunk_insidePart_lt (w := d₁) ⟨i, hi₁⟩
        have hlt₂ : cs₂[i].insidePart.semilength < d₂.semilength :=
          semilength_chunk_insidePart_lt (w := d₂) ⟨i, hi₂⟩
        have hev_i : rpfRealEval (cs₁[i].insidePart) = rpfRealEval (cs₂[i].insidePart) :=
          (chunkExpFn_nthPrime d₁ ⟨i, hi₁⟩).symm.trans
            ((hfn_eq ⟨Nat.nth Nat.Prime i, dyckPrimes_cov hd₁_all ⟨i, hi₁⟩⟩).trans
              (chunkExpFn_nthPrime d₂ ⟨i, hi₂⟩))
        rw [chunk_eq_insidePart_nest (List.getElem_mem hi₁),
          chunk_eq_insidePart_nest (List.getElem_mem hi₂),
          ih (cs₁[i].insidePart.semilength + cs₂[i].insidePart.semilength) (by omega)
            cs₁[i].insidePart cs₂[i].insidePart rfl
            (hch₁.2 _ (mem_dyckChunks_of_mem_basePart (List.getElem_mem hi₁)))
            (hch₂.2 _ (mem_dyckChunks_of_mem_basePart (List.getElem_mem hi₂))) hev_i]
      have hbase_eq : rpfRatBasePart d₁ = rpfRatBasePart d₂ := by
        rw [← dyckChunks_sum (rpfRatBasePart d₁), ← dyckChunks_sum (rpfRatBasePart d₂),
          ← hcs₁_def, ← hcs₂_def, hcs_eq]
      rw [← (rpfRatBasePart_add_trailing hd₁).2, ← (rpfRatBasePart_add_trailing hd₂).2,
        hbase_eq, htec_eq]
  exact fun d₁ hd₁ d₂ hd₂ heval ↦ aux (d₁.semilength + d₂.semilength) d₁ d₂ rfl hd₁ hd₂ heval

/-! ### Conditional range separation, superrational interpretation, and quasiminimality -/

/-- Under Schanuel's conjecture, `Set.range rpfRealEval` is a proper subset of `superrational`. -/
theorem range_rpfRealEval_ssubset_superrational (hS : Complex.SchanuelConjecture) :
    Set.range rpfRealEval ⊂ superrational :=
  ⟨by rintro x ⟨w, rfl⟩; exact rpfRealEval_mem_superrational w,
    fun hsub ↦ two_rpow_one_add_sqrt_two_notMem_range_rpfRealEval hS
      (hsub two_rpow_one_add_sqrt_two_mem_superrational)⟩

/-- Under Schanuel's conjecture, no interpretation over `stdQuasiMinRPFLang` valued in
`{ s : ℝ // s ∈ superrational }` can extend `rpfRealEval`, refuting surjectivity onto `𝕊` in
`def:StdMinimalRPFSuperrationalInterpretation` (`RPFs.tex` L1462). -/
theorem not_exists_quasiminimal_superrational_eval_extending_rpfRealEval
    (hS : Complex.SchanuelConjecture) :
    ¬ ∃ I : Interpretation DyckStep { s : ℝ // s ∈ superrational },
      I.lang = stdQuasiMinRPFLang ∧
        ∀ (d : DyckWord) (hd : d.toList ∈ I.lang),
          (I.eval ⟨d.toList, hd⟩).1 = rpfRealEval d := by
  rintro ⟨I, hlang, heval⟩
  obtain ⟨⟨w, hw⟩, h2⟩ :=
    I.surjective ⟨(2 : ℝ) ^ (1 + Real.sqrt 2), two_rpow_one_add_sqrt_two_mem_superrational⟩
  have hdyck : w ∈ dyckLanguage :=
    stdInflationLang_le_dyckLanguage 1 (stdQuasiMinRPFLang_def ▸ (hlang ▸ hw))
  rw [dyckLanguage_def] at hdyck
  obtain ⟨d, rfl⟩ := hdyck
  have hdr := heval d hw
  rw [h2] at hdr
  exact two_rpow_one_add_sqrt_two_notMem_range_rpfRealEval hS ⟨d, hdr.symm⟩

/-- Under Schanuel's conjecture, no Dyck-complete interpretation valued in
`{ s : ℝ // s ∈ superrational }` can extend `rpfRealEval`, refuting surjectivity onto `𝕊` in
`def:StdDyckCompleteRationalInterpretation` (`RPFs.tex` L1730). -/
theorem not_exists_dyckComplete_superrational_eval_extending_rpfRealEval
    (hS : Complex.SchanuelConjecture) :
    ¬ ∃ I : Interpretation DyckStep { s : ℝ // s ∈ superrational },
      I.IsDyckComplete ∧
        ∀ (d : DyckWord) (hd : d.toList ∈ I.lang),
          (I.eval ⟨d.toList, hd⟩).1 = rpfRealEval d := by
  rintro ⟨I, hcomp, heval⟩
  obtain ⟨⟨w, hw⟩, h2⟩ :=
    I.surjective ⟨(2 : ℝ) ^ (1 + Real.sqrt 2), two_rpow_one_add_sqrt_two_mem_superrational⟩
  have hdyck : w ∈ dyckLanguage := (interpretation_isDyckComplete_iff I).mp hcomp ▸ hw
  rw [dyckLanguage_def] at hdyck
  obtain ⟨d, rfl⟩ := hdyck
  have hdr := heval d hw
  rw [h2] at hdr
  exact two_rpow_one_add_sqrt_two_notMem_range_rpfRealEval hS ⟨d, hdr.symm⟩

/-- Standing-hypothesis non-vacuity witness for the superrational interpretation theorems:
`superrational` contains `0, 1, -1, -2/9, √2, √6, 2^√2, 2^(1+√2)`, `Set.range rpfRealEval` lies in
`superrational`, and `stdDyckCompleteRealRangeInterp` and `stdQuasiMinNatInterp` satisfy all
standing interpretation hypotheses. -/
theorem superrational_interpretations_nonvacuous :
    (0 : ℝ) ∈ superrational ∧ (1 : ℝ) ∈ superrational ∧ (-1 : ℝ) ∈ superrational ∧
      (-2 / 9 : ℝ) ∈ superrational ∧ Real.sqrt 2 ∈ superrational ∧ Real.sqrt 6 ∈ superrational ∧
      (2 : ℝ) ^ Real.sqrt 2 ∈ superrational ∧ (2 : ℝ) ^ (1 + Real.sqrt 2) ∈ superrational ∧
      Set.range rpfRealEval ⊆ superrational ∧
      stdDyckCompleteRealRangeInterp.IsDyckComplete ∧
      stdQuasiMinNatInterp.lang = stdQuasiMinRPFLang ∧ ¬ stdQuasiMinNatInterp.IsMinimal :=
  ⟨zero_mem_superrational, one_mem_superrational, neg_one_mem_superrational,
    by simpa using ratCast_mem_superrational (-2 / 9), sqrt_two_mem_superrational,
    sqrt_six_mem_superrational, two_rpow_sqrt_two_mem_superrational,
    two_rpow_one_add_sqrt_two_mem_superrational,
    fun _ ⟨w, hw⟩ ↦ hw ▸ rpfRealEval_mem_superrational w,
    stdDyckCompleteRealRangeInterp_isDyckComplete,
    stdQuasiMinNatInterp_lang, stdQuasiMinNatInterp_not_isMinimal⟩

private noncomputable def evalRealOfMemQuasiMin
    (w : { w : List DyckStep // w ∈ stdQuasiMinRPFLang }) : Set.range rpfRealEval :=
  let d : DyckWord := ⟨w.1,
    ((mem_dyckLanguage_iff w.1).mp ((mem_stdQuasiMinRPFLang_iff_avoids w.1).mp w.2).1).2,
    ((mem_dyckLanguage_iff w.1).mp ((mem_stdQuasiMinRPFLang_iff_avoids w.1).mp w.2).1).1⟩
  ⟨rpfRealEval d, ⟨d, rfl⟩⟩

private lemma evalRealOfMemQuasiMin_apply (d : DyckWord) (hd : d.toList ∈ stdQuasiMinRPFLang) :
    evalRealOfMemQuasiMin ⟨d.toList, hd⟩ = ⟨rpfRealEval d, ⟨d, rfl⟩⟩ := rfl

private lemma evalRealOfMemQuasiMin_surjective : Function.Surjective evalRealOfMemQuasiMin := by
  rintro ⟨x, w, rfl⟩
  have hx : rpfRealEval w ∈ rpfRealEval '' { d : DyckWord | d.toList ∈ stdQuasiMinRPFLang } :=
    rpfRealEval_image_stdQuasiMinRPFLang_eq_range.symm ▸ ⟨w, rfl⟩
  rcases hx with ⟨d, hd, hdw⟩
  exact ⟨⟨d.toList, hd⟩, Subtype.ext (by simpa [evalRealOfMemQuasiMin_apply] using hdw)⟩

/-- The superrational range interpretation over `stdQuasiMinRPFLang` valued in
`Set.range rpfRealEval` (minimal under `Complex.SchanuelConjecture`). -/
noncomputable def stdMinimalSuperratRangeInterp :
    Interpretation DyckStep (Set.range rpfRealEval) where
  lang := stdQuasiMinRPFLang
  eval := evalRealOfMemQuasiMin
  surjective := evalRealOfMemQuasiMin_surjective

@[simp]
theorem stdMinimalSuperratRangeInterp_lang :
    stdMinimalSuperratRangeInterp.lang = stdQuasiMinRPFLang := by rfl

@[simp]
theorem stdMinimalSuperratRangeInterp_eval_apply (d : DyckWord)
    (hd : d.toList ∈ stdMinimalSuperratRangeInterp.lang) :
    (stdMinimalSuperratRangeInterp.eval ⟨d.toList, hd⟩).1 = rpfRealEval d := by rfl

/-- Assuming Schanuel's conjecture, `stdMinimalSuperratRangeInterp` is minimal. -/
theorem stdMinimalSuperratRangeInterp_isMinimal (hS : Complex.SchanuelConjecture) :
    stdMinimalSuperratRangeInterp.IsMinimal := by
  rw [Interpretation.isMinimal_iff]
  refine ⟨fun a b hab ↦ ?_, evalRealOfMemQuasiMin_surjective⟩
  have hda : a.1 ∈ dyckLanguage :=
    ((mem_stdQuasiMinRPFLang_iff_avoids a.1).mp (stdMinimalSuperratRangeInterp_lang ▸ a.2)).1
  have hdb : b.1 ∈ dyckLanguage :=
    ((mem_stdQuasiMinRPFLang_iff_avoids b.1).mp (stdMinimalSuperratRangeInterp_lang ▸ b.2)).1
  rw [dyckLanguage_def] at hda hdb
  obtain ⟨da, hda_eq⟩ := hda
  obtain ⟨db, hdb_eq⟩ := hdb
  have hev : rpfRealEval da = rpfRealEval db := by
    have hval := congrArg Subtype.val hab
    have ha_ev : (stdMinimalSuperratRangeInterp.eval a).1 = rpfRealEval da := by
      have ha_sub : a = ⟨da.toList, hda_eq ▸ a.2⟩ := Subtype.ext hda_eq.symm
      rw [ha_sub, stdMinimalSuperratRangeInterp_eval_apply]
    have hb_ev : (stdMinimalSuperratRangeInterp.eval b).1 = rpfRealEval db := by
      have hb_sub : b = ⟨db.toList, hdb_eq ▸ b.2⟩ := Subtype.ext hdb_eq.symm
      rw [hb_sub, stdMinimalSuperratRangeInterp_eval_apply]
    rwa [← ha_ev, ← hb_ev]
  have ha_qm : da.toList ∈ stdQuasiMinRPFLang :=
    hda_eq ▸ (stdMinimalSuperratRangeInterp_lang ▸ a.2)
  have hb_qm : db.toList ∈ stdQuasiMinRPFLang :=
    hdb_eq ▸ (stdMinimalSuperratRangeInterp_lang ▸ b.2)
  exact Subtype.ext (hda_eq.symm.trans ((congrArg DyckWord.toList
    (rpfRealEval_injOn_stdQuasiMinRPFLang hS ha_qm hb_qm hev)).trans hdb_eq))

/-- Assuming Schanuel's conjecture, `stdQuasiMinRPFLang` is quasiminimal via
`stdMinimalSuperratRangeInterp` (minimal onto `Set.range rpfRealEval`) and `stdQuasiMinNatInterp`
(nonminimal onto `ℕ`). -/
theorem stdQuasiMinRPFLang_isQuasiminimal (hS : Complex.SchanuelConjecture) :
    Language.IsQuasiminimal stdQuasiMinRPFLang := by
  rw [isQuasiminimal_iff]
  exact ⟨⟨Set.range rpfRealEval, stdMinimalSuperratRangeInterp,
      stdMinimalSuperratRangeInterp_lang, stdMinimalSuperratRangeInterp_isMinimal hS⟩,
    ⟨ℕ, stdQuasiMinNatInterp, stdQuasiMinNatInterp_lang, stdQuasiMinNatInterp_not_isMinimal⟩⟩

/-- Under Schanuel's conjecture, `rpfRealEval` has no right inverse from `𝕊` (`superrational`)
to `DyckWord`, refuting surjectivity onto `𝕊` in `def:SuperrationalSpellingFunction`
(`RPFs.tex` L1362) and `def:Nonsurjective_Superrational_Spelling` (`RPFs.tex` L1340). -/
theorem not_exists_superrational_right_inv_rpfRealEval (hS : Complex.SchanuelConjecture) :
    ¬ ∃ γ : { s : ℝ // s ∈ superrational } → DyckWord, ∀ s, rpfRealEval (γ s) = s.1 := by
  rintro ⟨γ, hγ⟩
  exact two_rpow_one_add_sqrt_two_notMem_range_rpfRealEval hS
    ⟨γ ⟨(2 : ℝ) ^ (1 + Real.sqrt 2), two_rpow_one_add_sqrt_two_mem_superrational⟩,
      hγ ⟨(2 : ℝ) ^ (1 + Real.sqrt 2), two_rpow_one_add_sqrt_two_mem_superrational⟩⟩

/-- Under Schanuel's conjecture, mapping `sqrtPrimeDyckRegex` (`(10)*11101000`) under
`boolToDyckStep` characterizes precisely the quasiminimal Dyck superrationals evaluating under
`rpfRealEval` to square roots of primes (`RPFs.tex` Section 5.4, L2049). -/
theorem sqrtPrimeDyckRegex_map_matches_eq_sqrt_prime (hS : Complex.SchanuelConjecture) :
    (sqrtPrimeDyckRegex.map boolToDyckStep).matches' =
      { w : List DyckStep | ∃ d : DyckWord, d.toList = w ∧ d.toList ∈ stdQuasiMinRPFLang ∧
        ∃ k : ℕ, rpfRealEval d = Real.sqrt (Nat.nth Nat.Prime k) } := by
  rw [sqrtPrimeDyckRegex_map_matches_eq]
  refine Language.ext fun w ↦ ?_
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨d, hdw, hdqm, k, hdk⟩ ↦ ?_⟩
  · exact ⟨contiguousEmptyPairs k + ratCounterexampleWord, hk,
      contiguousEmptyPairs_add_ratCounterexampleWord_mem_stdQuasiMinRPFLang k,
      k, rpfRealEval_contiguousEmptyPairs_add_ratCounterexampleWord k⟩
  · refine ⟨k, ?_⟩
    have hqm' := contiguousEmptyPairs_add_ratCounterexampleWord_mem_stdQuasiMinRPFLang k
    have heq := rpfRealEval_injOn_stdQuasiMinRPFLang hS hqm' hdqm
      ((rpfRealEval_contiguousEmptyPairs_add_ratCounterexampleWord k).trans hdk.symm)
    rw [heq, hdw]

end Papers.arxiv_2102_02777
