module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Casel, Markus L. Schmid,
   "Fine-Grained Complexity of Regular Path Queries", arXiv:2101.01945,
   https://arxiv.org/abs/2101.01945, DOI: https://doi.org/10.46298/lmcs-19(4:15)2023. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01945.NonEnumCheckLowerOV
public import Papers.arxiv_2101_01945.NonEnumCheckLowerTri
public import Papers.arxiv_2101_01945.NonEnumEvalLowerBMM
public import Papers.arxiv_2101_01945.NonEnumEvalLowerSBMM

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6 (Static Enumeration Lower Bounds — Theorem 6.2)

Derives all four conditional lower bounds of **Theorem 6.2** (`simpleEnumLowerBounds`) directly
from Section 5 via the black-box enumerator wrappers `RAMEnumerator.toNonemptyDecider` and
`RAMEnumerator.toFullEval`:

1. Combined-complexity `OV` lower bound for delay `O(|D|^{2-ε} + |q|^2)` or `O(|D|^2 + |q|^{2-ε})`.
2. Combined-complexity combinatorial `BMM` lower bound for delay `O(|V_D|^{3-ε} + |q|^{3-ε})`.
3. Data-complexity `SBMM` lower bound for `O(|D| f(|q|))` preprocessing and `O(f(|q|))` delay.
4. Data-complexity combinatorial `BMM` lower bound for `O(|V_D|^{3-ε} f(|q|))` preprocessing and
   `O(|V_D|^{1-ε} f(|q|))` delay.
-/

namespace Papers.arxiv_2101_01945

public section

/-- Universal fuel expression `(|bank 1| * |bank 1|) + 1` for running `RAMEnumerator.toFullEval`
on `encodeDBQuery (D, q)`, guaranteeing `|D.rpqEvalNat q| + 1 ≤ fuel` and small `maxVal`. -/
@[expose] def rpqEnumFuelExpr : RAMExpr :=
  .binOp .add (.binOp .mul (.inLen 1) (.inLen 1)) (.lit 1)

theorem rpqEnumFuelExpr_eq :
    rpqEnumFuelExpr = .binOp .add (.binOp .mul (.inLen 1) (.inLen 1)) (.lit 1) := rfl

theorem rpqEvalNat_nonempty_iff {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) :
    (D.rpqEvalNat q).Nonempty ↔ rpqBoolePred (D, q) := by
  constructor
  · rintro ⟨⟨u, v⟩, hp⟩
    rw [AdjGraphDB.mem_rpqEvalNat_iff] at hp
    rcases hp with ⟨hu, hv, huv⟩
    exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), huv⟩
  · rintro ⟨⟨u, v⟩, huv⟩
    exact ⟨(u.val, v.val), (AdjGraphDB.mem_rpqEvalNat_iff D q u.val v.val).mpr
      ⟨u.isLt, v.isLt, huv⟩⟩

theorem rpqEvalNat_card_le_sq {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) :
    (D.rpqEvalNat q).card ≤ D.numVerts * D.numVerts := by
  have hsub : D.rpqEvalNat q ⊆ (Finset.range D.numVerts) ×ˢ (Finset.range D.numVerts) := by
    intro ⟨u, v⟩ hmem
    rw [AdjGraphDB.mem_rpqEvalNat_iff] at hmem
    simp [Finset.mem_product, Finset.mem_range, hmem.1, hmem.2.1]
  exact (Finset.card_le_card hsub).trans (by simp)

theorem rpqEnumFuelExpr_eval_ge {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) (r : ℕ → ℕ) :
    (D.rpqEvalNat q).card + 1 ≤ rpqEnumFuelExpr.eval (encodeDBQuery (D, q)) r := by
  have hbl1 : (encodeDBQuery (D, q)).bankLen 1 = D.numVerts * (Fintype.card Sym + 1) + 1 := by
    have hspec := encodeAdjGraph_spec D.toAdjSigmaGraph
    have hlen1 : (encodeDBQuery (D, q)).bankLen 1 =
      (encodeAdjGraph D.toAdjSigmaGraph).bankLen 1 := by
      simp [encodeDBQuery_eq, encodeAdjGraph_eq]
    rw [hlen1]
    exact hspec.2.1
  have hcard : (D.rpqEvalNat q).card ≤ D.numVerts * D.numVerts := rpqEvalNat_card_le_sq D q
  have hN_le : D.numVerts ≤ (encodeDBQuery (D, q)).bankLen 1 := by
    rw [hbl1]
    have h1 : 1 ≤ Fintype.card Sym + 1 := by omega
    have hmul : D.numVerts * 1 ≤ D.numVerts * (Fintype.card Sym + 1) :=
      Nat.mul_le_mul_left _ h1
    omega
  have hsq : D.numVerts * D.numVerts ≤
      (encodeDBQuery (D, q)).bankLen 1 * (encodeDBQuery (D, q)).bankLen 1 :=
    Nat.mul_le_mul hN_le hN_le
  simp only [rpqEnumFuelExpr, RAMExpr.eval_lit, RAMExpr.eval_inLen,
    RAMExpr.eval_binOp, RAMBinOp.eval_def]
  omega

theorem rpqEnumFuelExpr_maxVal_le {Sym : Type*} [Fintype Sym]
    (E : RAMEnumerator) (D : AdjGraphDB Sym) (q : RE Sym) (r : ℕ → ℕ) :
    rpqEnumFuelExpr.maxVal (encodeDBQuery (D, q)) r ≤
      ((encodeDBQuery (D, q)).baseBound + 2) ^ (E.wExp + 1) := by
  set inp := encodeDBQuery (D, q)
  set L := inp.bankLen 1
  have hL_le : L ≤ inp.baseBound := inp.bankLen_le_baseBound 1
  have hsq : L * L + 1 ≤ (inp.baseBound + 2) ^ 2 := by
    have h1 : L * L ≤ inp.baseBound * inp.baseBound := Nat.mul_le_mul hL_le hL_le
    nlinarith
  have hpow : (inp.baseBound + 2) ^ 2 ≤ (inp.baseBound + 2) ^ (E.wExp + 1) :=
    Nat.pow_le_pow_right (by omega) (by have := E.hwExp; omega)
  simp only [rpqEnumFuelExpr, RAMExpr.maxVal_lit, RAMExpr.maxVal_inLen,
    RAMExpr.maxVal_binOp, RAMExpr.eval_lit, RAMExpr.eval_inLen,
    RAMExpr.eval_binOp, RAMBinOp.eval_def]
  refine max_le (hsq.trans hpow) (max_le (max_le ((by omega : L * L ≤ L * L + 1).trans
    (hsq.trans hpow)) (max_le ?_ ?_)) ?_)
  · exact ((by nlinarith : L ≤ L * L + 1).trans (hsq.trans hpow))
  · exact ((by nlinarith : L ≤ L * L + 1).trans (hsq.trans hpow))
  · exact (Nat.one_le_pow _ _ (by omega))

/-- **Theorem 6.2** (`simpleEnumLowerBounds`): All four static conditional lower bounds for
`RPQ-Enum` inherited from Section 5:
1. Combined-complexity `OV` bound for delay & preprocessing `O(|D|^{2-ε} + |q|^2)` or
   `O(|D|^2 + |q|^{2-ε})` (`ε > 0`).
2. Combined-complexity combinatorial `BMM` bound for delay & preprocessing
   `O(|V_D|^{3-ε} + |q|^{3-ε})` (`ε > 0`).
3. Data-complexity `SBMM` bound for `O(|D| f(|q|))` preprocessing and `O(f(|q|))` delay.
4. Data-complexity combinatorial `BMM` bound for `O(|V_D|^{3-ε} f(|q|))` preprocessing and
   `O(|V_D|^{1-ε} f(|q|))` delay (`ε > 0`). -/
theorem simpleEnumLowerBounds (𝒞 : Set WordRAM)
    (hClosedBMM : ∀ T ∈ 𝒞, bmmOfTriangle T ∈ 𝒞)
    (hClosedTriOfBMM : ∀ M ∈ 𝒞, triangleOfBMM M ∈ 𝒞)
    (hClosedTri : ∀ M ∈ 𝒞, triangleToBooleWrap M ∈ 𝒞)
    (hClosedBTC : ∀ M ∈ 𝒞, booleToCheckWrap M ∈ 𝒞)
    (hClosedWit : ∀ M ∈ 𝒞, booleOfWitnessWrap M ∈ 𝒞)
    (hClosedEvalBMM : ∀ M ∈ 𝒞, bmmOfRPQEval M ∈ 𝒞) :
    -- Point 1: OV lower bound
    (∀ swap : Bool, ∀ ε : ℝ, 0 < ε →
      (∃ E : RAMEnumerator,
        E.Enumerates (encodeDBQuery (Sym := Option (Fin 3))) (fun p ↦ p.1.rpqEvalNat p.2) ∧
        E.HasPrepAndDelay (encodeDBQuery (Sym := Option (Fin 3))) (fun p ↦ p.1.rpqEvalNat p.2)
          (fun p ↦ if swap then
              (p.1.toGraphDB.graph.size : ℝ) ^ (2 - ε) + (p.2.size : ℝ) ^ (2 : ℕ)
            else
              (p.1.toGraphDB.graph.size : ℝ) ^ (2 : ℕ) + (p.2.size : ℝ) ^ (2 - ε))
          (fun p ↦ if swap then
              (p.1.toGraphDB.graph.size : ℝ) ^ (2 - ε) + (p.2.size : ℝ) ^ (2 : ℕ)
            else
              (p.1.toGraphDB.graph.size : ℝ) ^ (2 : ℕ) + (p.2.size : ℝ) ^ (2 - ε))) →
      ¬ OVHypothesis) ∧
    -- Point 2: Combinatorial BMM lower bound (combined complexity)
    (∀ ε : ℝ, 0 < ε →
      (∃ E : RAMEnumerator,
        E.toNonemptyDecider ∈ 𝒞 ∧
        E.Enumerates (encodeDBQuery (Sym := Fin 2)) (fun p ↦ p.1.rpqEvalNat p.2) ∧
        E.HasPrepAndDelay (encodeDBQuery (Sym := Fin 2)) (fun p ↦ p.1.rpqEvalNat p.2)
          (fun p ↦ (p.1.numVerts : ℝ) ^ (3 - ε) + (p.2.size : ℝ) ^ (3 - ε))
          (fun p ↦ (p.1.numVerts : ℝ) ^ (3 - ε) + (p.2.size : ℝ) ^ (3 - ε))) →
      ¬ ComBMMHypothesis 𝒞) ∧
    -- Point 3: SBMM lower bound (data complexity, linear prep & constant delay)
    (∀ f : ℕ → ℝ,
      (∃ E : RAMEnumerator,
        E.Enumerates (encodeDBQuery (Sym := Fin 1)) (fun p ↦ p.1.rpqEvalNat p.2) ∧
        E.HasPrepAndDelay (encodeDBQuery (Sym := Fin 1)) (fun p ↦ p.1.rpqEvalNat p.2)
          (fun p ↦ (p.1.toGraphDB.graph.size : ℝ) * f p.2.size)
          (fun p ↦ f p.2.size)) →
      ¬ SBMMHypothesis) ∧
    -- Point 4: Combinatorial BMM lower bound (data complexity)
    (∀ ε : ℝ, 0 < ε → ∀ f : ℕ → ℝ,
      (∃ E : RAMEnumerator,
        E.toFullEval rpqEnumFuelExpr ∈ 𝒞 ∧
        E.Enumerates (encodeDBQuery (Sym := Fin 1)) (fun p ↦ p.1.rpqEvalNat p.2) ∧
        E.HasPrepAndDelay (encodeDBQuery (Sym := Fin 1)) (fun p ↦ p.1.rpqEvalNat p.2)
          (fun p ↦ (p.1.numVerts : ℝ) ^ (3 - ε) * f p.2.size)
          (fun p ↦ (p.1.numVerts : ℝ) ^ (1 - ε) * f p.2.size)) →
      ¬ ComBMMHypothesis 𝒞) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Point 1: OV lower bound via `toNonemptyDecider` + Theorem 5.5
    intro swap ε hε ⟨E, henum, ⟨C₁, hC₁, hp⟩, ⟨C₂, hC₂, hd⟩⟩
    obtain ⟨hDec, hTime⟩ := E.toNonemptyDecider_spec
      (encodeDBQuery (Sym := Option (Fin 3))) (fun p ↦ p.1.rpqEvalNat p.2) henum
    apply (ccCheckLowerOVBoundsTheorem.2.1 swap ε hε)
    refine ⟨E.toNonemptyDecider, fun D q _ ↦ ?_, C₁ + C₂ + 4, by positivity, fun D q _ ↦ ?_⟩
    · obtain ⟨hwb, hlen, hiff⟩ := hDec (D, q)
      exact ⟨hwb, hlen, hiff.trans (rpqEvalNat_nonempty_iff D q)⟩
    · have ht : (E.toNonemptyDecider.time (encodeDBQuery (D, q)) : ℝ) ≤
          ((E.runAll (encodeDBQuery (D, q)) ((D.rpqEvalNat q).card + 1)).2.1 : ℝ) +
          ((E.runAll (encodeDBQuery (D, q)) ((D.rpqEvalNat q).card + 1)).2.2.1 : ℝ) + 4 := by
        exact_mod_cast hTime (D, q)
      have h1 := hp (D, q)
      have h2 := hd (D, q)
      have hge1 : (1 : ℝ) ≤ max 1 (if swap then
          (D.toGraphDB.graph.size : ℝ) ^ (2 - ε) + (q.size : ℝ) ^ (2 : ℕ)
        else
          (D.toGraphDB.graph.size : ℝ) ^ (2 : ℕ) + (q.size : ℝ) ^ (2 - ε)) := le_max_left _ _
      linarith
  · -- Point 2: Combinatorial BMM lower bound via `toNonemptyDecider` + Theorem 5.6
    intro ε hε ⟨E, hE_mem, henum, ⟨C₁, hC₁, hp⟩, ⟨C₂, hC₂, hd⟩⟩
    obtain ⟨hDec, hTime⟩ := E.toNonemptyDecider_spec
      (encodeDBQuery (Sym := Fin 2)) (fun p ↦ p.1.rpqEvalNat p.2) henum
    apply (ccCheckLowerTriangleBoundsTheorem 𝒞 hClosedBMM hClosedTriOfBMM hClosedTri hClosedBTC
      hClosedWit).1 ε hε
    refine ⟨E.toNonemptyDecider, hE_mem, fun ⟨D, q⟩ ↦ ?_, C₁ + C₂ + 4, by positivity,
      fun ⟨D, q⟩ ↦ ?_⟩
    · obtain ⟨hwb, hlen, hiff⟩ := hDec (D, q)
      exact ⟨hwb, hlen, hiff.trans (rpqEvalNat_nonempty_iff D q)⟩
    · have ht : (E.toNonemptyDecider.time (encodeDBQuery (D, q)) : ℝ) ≤
          ((E.runAll (encodeDBQuery (D, q)) ((D.rpqEvalNat q).card + 1)).2.1 : ℝ) +
          ((E.runAll (encodeDBQuery (D, q)) ((D.rpqEvalNat q).card + 1)).2.2.1 : ℝ) + 4 := by
        exact_mod_cast hTime (D, q)
      have h1 := hp (D, q)
      have h2 := hd (D, q)
      have hge1 : (1 : ℝ) ≤ max 1 ((D.numVerts : ℝ) ^ (3 - ε) + (q.size : ℝ) ^ (3 - ε)) :=
        le_max_left _ _
      linarith
  · -- Point 3: SBMM lower bound via `toFullEval` + `sbmmOfRPQEval_spec`
    intro f ⟨E, henum, ⟨C₁, hC₁, hp⟩, ⟨C₂, hC₂, hd⟩⟩ hSBMM
    obtain ⟨hComp, hTime⟩ := E.toFullEval_spec (encodeDBQuery (Sym := Fin 1))
      (fun p ↦ p.1.rpqEvalNat p.2) rpqEnumFuelExpr henum
      (fun ⟨D, q⟩ r ↦ rpqEnumFuelExpr_eval_ge D q r)
      (fun ⟨D, q⟩ r ↦ rpqEnumFuelExpr_maxVal_le E D q r)
    obtain ⟨hS_comp, hS_step⟩ := sbmmOfRPQEval_spec (E.toFullEval rpqEnumFuelExpr) hComp
    set fg : ℝ := max 1 (f qTwoA.size)
    have hfg1 : (1 : ℝ) ≤ fg := le_max_left _ _
    have hf_le : f qTwoA.size ≤ fg := le_max_right _ _
    apply hSBMM
    refine ⟨sbmmOfRPQEval (E.toFullEval rpqEnumFuelExpr), hS_comp,
      27 * C₁ * fg + 18 * C₂ * fg + 320, by positivity, fun I ↦ ?_⟩
    set D := sbmmDB I
    have hstepR : ((sbmmOfRPQEval (E.toFullEval rpqEnumFuelExpr)).time (encodeSBMM I) : ℝ) ≤
        3 * ((E.toFullEval rpqEnumFuelExpr).time (encodeDBQuery (D, qTwoA)) : ℝ) +
        140 * (I.totalEntries : ℝ) + 100 := by exact_mod_cast hS_step I
    have ht : ((E.toFullEval rpqEnumFuelExpr).time (encodeDBQuery (D, qTwoA)) : ℝ) ≤
        3 * ((E.runAll (encodeDBQuery (D, qTwoA)) ((D.rpqEvalNat qTwoA).card + 1)).2.1 : ℝ) +
        (3 * ((E.runAll (encodeDBQuery (D, qTwoA)) ((D.rpqEvalNat qTwoA).card + 1)).2.2.1 : ℝ) +
          6) *
          (((D.rpqEvalNat qTwoA).card : ℝ) + 1) + (rpqEnumFuelExpr.ops : ℝ) + 10 := by
      exact_mod_cast hTime (D, qTwoA)
    have hops : (rpqEnumFuelExpr.ops : ℝ) = 2 := by norm_num [rpqEnumFuelExpr]
    rw [hops] at ht
    set m : ℝ := (I.totalEntries : ℝ)
    set S : ℝ := max 1 m
    have h1S : (1 : ℝ) ≤ S := le_max_left _ _
    have hmS : m ≤ S := le_max_right _ _
    have hsD_le : (D.toGraphDB.graph.size : ℝ) ≤ 3 * m := by
      have h1 := sbmmDB_size_le I
      have htot : I.totalEntries = I.listA.length + I.listB.length + I.prodSet.card := rfl
      have hnat : D.toGraphDB.graph.size ≤ 3 * I.totalEntries := by dsimp only [D]; omega
      dsimp only [m]; exact_mod_cast hnat
    have hcQ_le : ((D.rpqEvalNat qTwoA).card : ℝ) ≤ m := by
      have hcard := sbmmDB_eval_card I
      have htot : I.totalEntries = I.listA.length + I.listB.length + I.prodSet.card := rfl
      have hnat : (D.rpqEvalNat qTwoA).card ≤ I.totalEntries := by dsimp only [D]; omega
      dsimp only [m]; exact_mod_cast hnat
    have h_p_arg : max 1 ((D.toGraphDB.graph.size : ℝ) * f qTwoA.size) ≤ 3 * fg * S := by
      refine max_le ?_ ?_
      · have h1 := one_le_mul_of_one_le_of_one_le hfg1 h1S; linarith
      · have h1 : (D.toGraphDB.graph.size : ℝ) * f qTwoA.size ≤
            (D.toGraphDB.graph.size : ℝ) * fg :=
          mul_le_mul_of_nonneg_left hf_le (Nat.cast_nonneg _)
        have h2 : (D.toGraphDB.graph.size : ℝ) * fg ≤ (3 * S) * fg :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        linarith
    have h_p : ((E.runAll (encodeDBQuery (D, qTwoA)) ((D.rpqEvalNat qTwoA).card + 1)).2.1 : ℝ) ≤
        3 * C₁ * fg * S := by
      have := (hp (D, qTwoA)).trans (mul_le_mul_of_nonneg_left h_p_arg hC₁.le)
      linarith
    have h_d : ((E.runAll (encodeDBQuery (D, qTwoA)) ((D.rpqEvalNat qTwoA).card + 1)).2.2.1 : ℝ) ≤
        C₂ * fg := by
      simpa [fg] using hd (D, qTwoA)
    have h_mul : (3 * ((E.runAll (encodeDBQuery (D, qTwoA))
        ((D.rpqEvalNat qTwoA).card + 1)).2.2.1 : ℝ) + 6) * (((D.rpqEvalNat qTwoA).card : ℝ) + 1) ≤
        (3 * C₂ * fg + 6) * (2 * S) := by
      have h1 : 3 * ((E.runAll (encodeDBQuery (D, qTwoA))
          ((D.rpqEvalNat qTwoA).card + 1)).2.2.1 : ℝ) + 6 ≤ 3 * C₂ * fg + 6 := by linarith
      have h2 : ((D.rpqEvalNat qTwoA).card : ℝ) + 1 ≤ 2 * S := by linarith
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith
  · -- Point 4: Combinatorial BMM lower bound via `toFullEval` + `bmmOfRPQEval_spec`
    intro ε hε f ⟨E, hE_mem, henum, ⟨C₁, hC₁, hp⟩, ⟨C₂, hC₂, hd⟩⟩ hBMM
    obtain ⟨hComp, hTime⟩ := E.toFullEval_spec (encodeDBQuery (Sym := Fin 1))
      (fun p ↦ p.1.rpqEvalNat p.2) rpqEnumFuelExpr henum
      (fun ⟨D, q⟩ r ↦ rpqEnumFuelExpr_eval_ge D q r)
      (fun ⟨D, q⟩ r ↦ rpqEnumFuelExpr_maxVal_le E D q r)
    obtain ⟨hB_comp, hB_step⟩ := bmmOfRPQEval_spec (E.toFullEval rpqEnumFuelExpr) hComp
    let δ : ℝ := min 1 ε
    have hδ_pos : 0 < δ := lt_min zero_lt_one hε
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_leε : δ ≤ ε := min_le_right _ _
    have hω_ge2 : (2 : ℝ) ≤ 3 - δ := by linarith
    set fg : ℝ := max 1 (f qTwoA.size)
    have hfg1 : (1 : ℝ) ≤ fg := le_max_left _ _
    have hf_le : f qTwoA.size ≤ fg := le_max_right _ _
    apply hBMM δ hδ_pos
    refine ⟨bmmOfRPQEval (E.toFullEval rpqEnumFuelExpr), hClosedEvalBMM _ hE_mem, hB_comp,
      9 * C₁ * 27 * fg + 18 * C₂ * 27 * fg + 400, by positivity, fun I ↦ ?_⟩
    set D := bmmDB I
    have hstepR : ((bmmOfRPQEval (E.toFullEval rpqEnumFuelExpr)).time (encodeBMM I) : ℝ) ≤
        3 * ((E.toFullEval rpqEnumFuelExpr).time (encodeDBQuery (D, qTwoA)) : ℝ) +
        45 * (I.n : ℝ) * (I.n : ℝ) + 55 * (I.n : ℝ) + 80 := by exact_mod_cast hB_step I
    have ht : ((E.toFullEval rpqEnumFuelExpr).time (encodeDBQuery (D, qTwoA)) : ℝ) ≤
        3 * ((E.runAll (encodeDBQuery (D, qTwoA)) ((D.rpqEvalNat qTwoA).card + 1)).2.1 : ℝ) +
        (3 * ((E.runAll (encodeDBQuery (D, qTwoA)) ((D.rpqEvalNat qTwoA).card + 1)).2.2.1 : ℝ) +
          6) *
          (((D.rpqEvalNat qTwoA).card : ℝ) + 1) + (rpqEnumFuelExpr.ops : ℝ) + 10 := by
      exact_mod_cast hTime (D, qTwoA)
    have hops : (rpqEnumFuelExpr.ops : ℝ) = 2 := by norm_num [rpqEnumFuelExpr]
    rw [hops] at ht
    set n : ℝ := (I.n : ℝ)
    set S : ℝ := max 1 (n ^ (3 - δ))
    have h1S : (1 : ℝ) ≤ S := le_max_left _ _
    have hpowS : n ^ (3 - δ) ≤ S := le_max_right _ _
    have hN_eq : (D.numVerts : ℝ) = 3 * n := by
      have : D.numVerts = 3 * I.n := by
        dsimp [D, bmmDB_eq, threeLayerDB_numVerts]; omega
      dsimp only [n]; exact_mod_cast this
    have hcQ_le : ((D.rpqEvalNat qTwoA).card : ℝ) ≤ 9 * n * n := by
      have h1 : (D.rpqEvalNat qTwoA).card ≤ D.numVerts * D.numVerts := rpqEvalNat_card_le_sq D qTwoA
      have h2 : (D.numVerts : ℝ) * (D.numVerts : ℝ) = 9 * n * n := by rw [hN_eq]; ring
      have h1R : ((D.rpqEvalNat qTwoA).card : ℝ) ≤ (D.numVerts : ℝ) * (D.numVerts : ℝ) := by
        exact_mod_cast h1
      linarith
    by_cases hn0 : I.n = 0
    · have hN0 : D.numVerts = 0 := by
        dsimp [D, bmmDB_eq, threeLayerDB_numVerts]; omega
      have hc0 : (D.rpqEvalNat qTwoA).card = 0 := by
        have := rpqEvalNat_card_le_sq D qTwoA; rw [hN0] at this; omega
      have h0pow : ∀ r : ℝ, (0 : ℝ) ^ r ≤ 1 := fun r ↦ by
        by_cases hr : r = 0
        · rw [hr, Real.rpow_zero]
        · rw [Real.zero_rpow hr]; norm_num
      have h_p_arg : max 1 ((D.numVerts : ℝ) ^ (3 - ε) * f qTwoA.size) ≤ fg := by
        rw [hN0, Nat.cast_zero]
        refine max_le hfg1 ?_
        have h1 : (0 : ℝ) ^ (3 - ε) * f qTwoA.size ≤ (0 : ℝ) ^ (3 - ε) * fg :=
          mul_le_mul_of_nonneg_left hf_le (by positivity)
        have h2 : (0 : ℝ) ^ (3 - ε) * fg ≤ 1 * fg :=
          mul_le_mul_of_nonneg_right (h0pow (3 - ε)) (by linarith)
        linarith
      have h_d_arg : max 1 ((D.numVerts : ℝ) ^ (1 - ε) * f qTwoA.size) ≤ fg := by
        rw [hN0, Nat.cast_zero]
        refine max_le hfg1 ?_
        have h1 : (0 : ℝ) ^ (1 - ε) * f qTwoA.size ≤ (0 : ℝ) ^ (1 - ε) * fg :=
          mul_le_mul_of_nonneg_left hf_le (by positivity)
        have h2 : (0 : ℝ) ^ (1 - ε) * fg ≤ 1 * fg :=
          mul_le_mul_of_nonneg_right (h0pow (1 - ε)) (by linarith)
        linarith
      have h_p := (hp (D, qTwoA)).trans (mul_le_mul_of_nonneg_left h_p_arg hC₁.le)
      have h_d := (hd (D, qTwoA)).trans (mul_le_mul_of_nonneg_left h_d_arg hC₂.le)
      dsimp only at h_p h_d
      rw [hc0] at h_p h_d
      have hn_eq0 : n = 0 := by simp [n, hn0]
      rw [hc0, Nat.cast_zero] at ht
      rw [hn_eq0] at hstepR
      have hC1_le : C₁ * fg ≤ C₁ * fg * S := le_mul_of_one_le_right (by positivity) h1S
      have hC2_le : C₂ * fg ≤ C₂ * fg * S := le_mul_of_one_le_right (by positivity) h1S
      linarith
    · have hn1 : (1 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast Nat.pos_of_ne_zero hn0
      have h3n1 : (1 : ℝ) ≤ 3 * n := by linarith
      have h3_3 : (3 : ℝ) ^ (3 - δ) ≤ 27 := by
        calc (3 : ℝ) ^ (3 - δ) ≤ (3 : ℝ) ^ (3 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 27 := by norm_num
      have h3_1 : (3 : ℝ) ^ (1 - δ) ≤ 3 := by
        calc (3 : ℝ) ^ (1 - δ) ≤ (3 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 3 := Real.rpow_one 3
      have hN3_le : (D.numVerts : ℝ) ^ (3 - ε) ≤ 27 * n ^ (3 - δ) := by
        rw [hN_eq]
        calc (3 * n) ^ (3 - ε) ≤ (3 * n) ^ (3 - δ) :=
              Real.rpow_le_rpow_of_exponent_le h3n1 (by linarith)
          _ = (3 : ℝ) ^ (3 - δ) * n ^ (3 - δ) := Real.mul_rpow (by positivity) (by positivity)
          _ ≤ 27 * n ^ (3 - δ) := mul_le_mul_of_nonneg_right h3_3 (by positivity)
      have hN1_le : (D.numVerts : ℝ) ^ (1 - ε) ≤ 3 * n ^ (1 - δ) := by
        rw [hN_eq]
        calc (3 * n) ^ (1 - ε) ≤ (3 * n) ^ (1 - δ) :=
              Real.rpow_le_rpow_of_exponent_le h3n1 (by linarith)
          _ = (3 : ℝ) ^ (1 - δ) * n ^ (1 - δ) := Real.mul_rpow (by positivity) (by positivity)
          _ ≤ 3 * n ^ (1 - δ) := mul_le_mul_of_nonneg_right h3_1 (by positivity)
      have hnsq_le : n * n ≤ n ^ (3 - δ) := by
        calc n * n = n ^ (2 : ℝ) := by norm_cast; ring
          _ ≤ n ^ (3 - δ) := Real.rpow_le_rpow_of_exponent_le hn1 hω_ge2
      have hnsq_S : n * n ≤ S := hnsq_le.trans hpowS
      have hn_le_S : n ≤ S := (le_mul_of_one_le_right (by linarith) hn1).trans hnsq_S
      have hpow1_ge1 : (1 : ℝ) ≤ n ^ (1 - δ) := Real.one_le_rpow hn1 (by linarith)
      have hmul_pow : n ^ (1 - δ) * (n * n) = n ^ (3 - δ) := by
        have hpos : 0 < n := by linarith
        calc n ^ (1 - δ) * (n * n) = n ^ (1 - δ) * n ^ (2 : ℝ) := by norm_cast; ring
          _ = n ^ ((1 - δ) + 2) := (Real.rpow_add hpos _ _).symm
          _ = n ^ (3 - δ) := by ring_nf
      have h_p_arg : max 1 ((D.numVerts : ℝ) ^ (3 - ε) * f qTwoA.size) ≤ 27 * fg * S := by
        refine max_le ?_ ?_
        · have h1 := one_le_mul_of_one_le_of_one_le hfg1 h1S; linarith
        · have h1 : (D.numVerts : ℝ) ^ (3 - ε) * f qTwoA.size ≤
              (D.numVerts : ℝ) ^ (3 - ε) * fg := mul_le_mul_of_nonneg_left hf_le (by positivity)
          have h2 : (D.numVerts : ℝ) ^ (3 - ε) * fg ≤ 27 * n ^ (3 - δ) * fg :=
            mul_le_mul_of_nonneg_right hN3_le (by positivity)
          have h3 : 27 * n ^ (3 - δ) * fg ≤ 27 * S * fg :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          linarith
      have h_d_arg : max 1 ((D.numVerts : ℝ) ^ (1 - ε) * f qTwoA.size) ≤
          3 * n ^ (1 - δ) * fg := by
        refine max_le ?_ ?_
        · have h1 := one_le_mul_of_one_le_of_one_le hpow1_ge1 hfg1; linarith
        · have h1 : (D.numVerts : ℝ) ^ (1 - ε) * f qTwoA.size ≤
              (D.numVerts : ℝ) ^ (1 - ε) * fg := mul_le_mul_of_nonneg_left hf_le (by positivity)
          have h2 : (D.numVerts : ℝ) ^ (1 - ε) * fg ≤ 3 * n ^ (1 - δ) * fg :=
            mul_le_mul_of_nonneg_right hN1_le (by positivity)
          linarith
      have h_p := (hp (D, qTwoA)).trans (mul_le_mul_of_nonneg_left h_p_arg hC₁.le)
      have h_d := (hd (D, qTwoA)).trans (mul_le_mul_of_nonneg_left h_d_arg hC₂.le)
      dsimp only at h_p h_d
      have h_mul : (3 * ((E.runAll (encodeDBQuery (D, qTwoA))
          ((D.rpqEvalNat qTwoA).card + 1)).2.2.1 : ℝ) + 6) *
          (((D.rpqEvalNat qTwoA).card : ℝ) + 1) ≤
          (3 * (C₂ * (3 * n ^ (1 - δ) * fg)) + 6) * (9 * n * n + 1) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      have hpow1_le3 : n ^ (1 - δ) ≤ n ^ (3 - δ) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      have hexpand : (3 * (C₂ * (3 * n ^ (1 - δ) * fg)) + 6) * (9 * n * n + 1) ≤
          6 * C₂ * 27 * fg * S + 60 * S := by
        have hterm : n ^ (1 - δ) * (9 * n * n + 1) ≤ 10 * n ^ (3 - δ) := by
          have : n ^ (1 - δ) * (9 * n * n) = 9 * (n ^ (1 - δ) * (n * n)) := by ring
          rw [mul_add, this, hmul_pow, mul_one]; linarith
        have hfg_mul : 9 * C₂ * fg * (n ^ (1 - δ) * (9 * n * n + 1)) ≤
            9 * C₂ * fg * (10 * n ^ (3 - δ)) :=
          mul_le_mul_of_nonneg_left hterm (by positivity)
        have hfg_S : 90 * C₂ * fg * n ^ (3 - δ) ≤ 90 * C₂ * fg * S :=
          mul_le_mul_of_nonneg_left hpowS (by positivity)
        have hC2_nn : (0 : ℝ) ≤ C₂ * fg * S := by positivity
        have hmain_eq : (3 * (C₂ * (3 * n ^ (1 - δ) * fg)) + 6) * (9 * n * n + 1) =
            9 * C₂ * fg * (n ^ (1 - δ) * (9 * n * n + 1)) + 6 * (9 * n * n + 1) := by ring
        rw [hmain_eq]
        linarith
      linarith

/-- Witness explaining why `ε > 0` (as used in the proofs of Theorems 6.2, 6.3, 7.6, and 7.11) is
strictly required rather than `ε ≥ 0`: at `ε = 0`, the cross-product `O(|D| |q|)` bound already
satisfies `|D| |q| ≤ |D|^2 + |q|^2` and `|V|^2 |q| ≤ |V|^3 + |q|^3`, and naive `BMM` runs in
`O(n^{3 - 0})` unconditionally. -/
theorem eps_zero_boundary_witness :
    (∀ d q : ℝ, 0 ≤ d → 0 ≤ q → d * q ≤ d ^ (2 : ℕ) + q ^ (2 : ℕ)) ∧
    (∀ v q : ℝ, 0 ≤ v → 0 ≤ q → v ^ (2 : ℕ) * q ≤ v ^ (3 : ℕ) + q ^ (3 : ℕ)) := by
  refine ⟨fun d q _ _ ↦ by nlinarith [sq_nonneg (d - q)], fun v q hv hq ↦ ?_⟩
  by_cases h : v ≤ q
  · have h1 : v ^ (2 : ℕ) * q ≤ q ^ (3 : ℕ) := by
      calc v ^ (2 : ℕ) * q ≤ q ^ (2 : ℕ) * q :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv h 2) hq
        _ = q ^ (3 : ℕ) := by ring
    have h2 : (0 : ℝ) ≤ v ^ (3 : ℕ) := by positivity
    linarith
  · have h' : q ≤ v := (lt_of_not_ge h).le
    have h1 : v ^ (2 : ℕ) * q ≤ v ^ (3 : ℕ) := by
      calc v ^ (2 : ℕ) * q ≤ v ^ (2 : ℕ) * v := mul_le_mul_of_nonneg_left h' (by positivity)
        _ = v ^ (3 : ℕ) := by ring
    have h2 : (0 : ℝ) ≤ q ^ (3 : ℕ) := by positivity
    linarith

end

end Papers.arxiv_2101_01945
