module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhiruk Lahiri, Ilan Newman, Nithin Varma,
   "Parameterized Convexity Testing", arXiv:2110.13012, https://arxiv.org/abs/2110.13012.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13012.YaoSawtooth
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Faber–Schauder Adaptive Distinguishing Bound (Cramer-Shift Method)

This module proves the core `Ω(log m)` adaptive lower bound on `Fin (2^L + 1)` supporting Section 5
of Abhiruk Lahiri, Ilan Newman, and Nithin Varma, *Parameterized Convexity Testing*
(`arXiv:2110.13012`), via greedy pivot selection, Cramer's-rule integer lattice shifts, and
transcript-invariance double counting.

## Main results

* `exists_cramer_shift`: for any query list `xs : List (Fin (2^L + 1))` (`L ≥ 5`), there exists a
  pivot set `P` of size at most `xs.length` such that every non-pivot level `tStar ∉ P` admits a
  small integer shift `Δv` preserving `fsFunc L v` on all queried points while shifting coordinate
  `tStar` by `-3 * A_{tStar}`.
* `fs_det_distinguish_bound`: any deterministic `q`-query adaptive algorithm distinguishes `fsBox0`
  from the uniform mixture of `fsBox1 L tStar` (`4 ≤ tStar < L`) with advantage at most
  `q / (L - 4) + 1 / (32 * L)`.
-/

public section

namespace Papers.arxiv_2110_13012

open Finset Cslib Matrix

/-! ### Linear-Algebraic Pivot Columns and Integer Cramer Shifts -/

/-- Determinant bound for any `P × P` integer matrix (`|P| ≤ L`) with entries bounded by `2^L`:
`|A.det| ≤ L! * 2^(L^2)`. -/
private theorem abs_det_le_factorial_pow {P : Type*} [Fintype P] [DecidableEq P]
    {L : ℕ} (hP : Fintype.card P ≤ L) (A : Matrix P P ℤ)
    (hA : ∀ i j, |A i j| ≤ (2 ^ L : ℤ)) :
    |A.det| ≤ ((L.factorial * 2 ^ (L ^ 2) : ℕ) : ℤ) := by
  rw [Matrix.det_apply]
  have hterm : ∀ σ : Equiv.Perm P,
      |Equiv.Perm.sign σ • ∏ i : P, A (σ i) i| ≤ ((2 ^ L : ℤ) ^ Fintype.card P) := by
    intro σ
    rw [Units.smul_def, smul_eq_mul, abs_mul]
    have hsign : |(Equiv.Perm.sign σ : ℤ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign, one_mul, Finset.abs_prod]
    have hprod_le : ∀ S : Finset P, ∏ i ∈ S, |A (σ i) i| ≤ ∏ _i ∈ S, (2 ^ L : ℤ) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hA (σ a) a) ih (Finset.prod_nonneg fun _ _ => abs_nonneg _)
          (by positivity)
    calc ∏ i : P, |A (σ i) i| ≤ ∏ _i : P, (2 ^ L : ℤ) := hprod_le Finset.univ
      _ = (2 ^ L : ℤ) ^ Fintype.card P := by rw [Finset.prod_const, Finset.card_univ]
  calc |∑ σ : Equiv.Perm P, Equiv.Perm.sign σ • ∏ i : P, A (σ i) i|
      ≤ ∑ σ : Equiv.Perm P, |Equiv.Perm.sign σ • ∏ i : P, A (σ i) i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm P, (2 ^ L : ℤ) ^ Fintype.card P := sum_le_sum fun σ _ => hterm σ
    _ = ((Fintype.card P).factorial : ℤ) * (2 ^ L : ℤ) ^ Fintype.card P := by
        rw [sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]
    _ ≤ (L.factorial : ℤ) * (2 ^ L : ℤ) ^ L := by
        have h1 : ((Fintype.card P).factorial : ℤ) ≤ (L.factorial : ℤ) :=
          Int.ofNat_le.mpr (Nat.factorial_le hP)
        have h2 : (2 ^ L : ℤ) ^ Fintype.card P ≤ (2 ^ L : ℤ) ^ L :=
          pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 2)) hP
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = ((L.factorial * 2 ^ (L ^ 2) : ℕ) : ℤ) := by
        push_cast; rw [← pow_mul, sq]

/-- Pivot-set and Cramer-shift lemma: for any query list `xs : List (Fin (2^L + 1))` (`L ≥ 5`),
there is a pivot set `P : Finset (Fin L)` with `P.card ≤ xs.length` such that for every
non-pivot level `tStar ∉ P`, there exists an integer shift `Δv : Fin L → ℤ` satisfying:
1. `Δv tStar = -3 * A_{tStar}`,
2. for every `t ≠ tStar`, `|Δv t| ≤ A_t / (64 * L^2)`,
3. for every `v : Fin L → ℤ` and every `x ∈ xs`, `fsFunc L (v + Δv) x = fsFunc L v x`. -/
theorem exists_cramer_shift {L : ℕ} (hL : 5 ≤ L) (xs : List (Fin (2 ^ L + 1))) :
    ∃ P : Finset (Fin L), P.card ≤ xs.length ∧
      ∀ tStar : Fin L, tStar ∉ P →
        ∃ Δv : Fin L → ℤ,
          Δv tStar = -3 * (fsA L tStar.val : ℤ) ∧
          (∀ t : Fin L, t ≠ tStar → |Δv t| ≤ ((fsA L t.val / (64 * L ^ 2) : ℕ) : ℤ)) ∧
          (∀ (v : Fin L → ℤ), ∀ x ∈ xs, fsFunc L (v + Δv) x = fsFunc L v x) := by
  classical
  let m := xs.length
  let colIdx : Fin L → Fin L := fun c => ⟨L - 1 - c.val, by omega⟩
  have hcol_inv : ∀ c : Fin L, colIdx (colIdx c) = c := fun c => Fin.ext (by dsimp [colIdx]; omega)
  let Mint : Matrix (Fin m) (Fin L) ℤ := fun i c => -(sawtooth (colIdx c).val (xs[i]).val : ℤ)
  let Mrat : Matrix (Fin m) (Fin L) ℚ := Mint.map Int.cast
  have hMint_le : ∀ i c, |Mint i c| ≤ (2 ^ L : ℤ) := by
    intro i c
    dsimp only [Mint]
    rw [abs_neg, Int.abs_natCast]
    have h1 : sawtooth (colIdx c).val (xs[i]).val ≤ 2 ^ (colIdx c).val := sawtooth_le _ _
    have h2 : 2 ^ (colIdx c).val ≤ 2 ^ L :=
      Nat.pow_le_pow_right (by decide) (le_of_lt (colIdx c).isLt)
    exact_mod_cast le_trans h1 h2
  -- Greedy left-to-right pivot columns in reverse level order.
  let Pc : Finset (Fin L) := Finset.univ.filter (fun c =>
    Mrat.col c ∉ Submodule.span ℚ (Mrat.col '' {c' : Fin L | c' < c}))
  -- Step 1: The pivot columns are linearly independent over `ℚ`.
  have hli_Pc : LinearIndependent ℚ (fun p : Pc => Mrat.col p.val) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    by_contra hne
    push Not at hne
    let S : Finset Pc := Finset.univ.filter (fun p : Pc => f p ≠ 0)
    have hSne : S.Nonempty := by
      obtain ⟨p, hp⟩ := hne
      exact ⟨p, mem_filter.mpr ⟨mem_univ p, hp⟩⟩
    let pmax : Pc := S.max' hSne
    have hpmax_mem : pmax ∈ S := Finset.max'_mem S hSne
    have hfpmax : f pmax ≠ 0 := (mem_filter.mp hpmax_mem).2
    have hsum_S : ∑ p ∈ S, f p • Mrat.col p.val = 0 := by
      rw [← hf]
      exact (Finset.sum_subset (subset_univ S) fun p _ hpS => by
        have : f p = 0 := by
          by_contra h0; exact hpS (mem_filter.mpr ⟨mem_univ p, h0⟩)
        rw [this, zero_smul])
    rw [← Finset.add_sum_erase _ _ hpmax_mem] at hsum_S
    have hsolve : Mrat.col pmax.val =
        ∑ p ∈ S.erase pmax, (-(f p / f pmax)) • Mrat.col p.val := by
      have h1 : f pmax • Mrat.col pmax.val = -∑ p ∈ S.erase pmax, f p • Mrat.col p.val :=
        eq_neg_of_add_eq_zero_left hsum_S
      have h2 := congrArg (fun v => (f pmax)⁻¹ • v) h1
      rw [inv_smul_smul₀ hfpmax, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib] at h2
      rw [h2]
      refine sum_congr rfl fun p _ => ?_
      rw [smul_smul, ← neg_smul]
      congr 1; field_simp [hfpmax]
    have hmem_span : Mrat.col pmax.val ∈
        Submodule.span ℚ (Mrat.col '' {c' : Fin L | c' < pmax.val}) := by
      rw [hsolve]
      refine Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _ ?_
      refine Submodule.subset_span ⟨p.val, ?_, rfl⟩
      have hpS : p ∈ S := mem_of_mem_erase hp
      have hp_ne : p ≠ pmax := ne_of_mem_erase hp
      have hp_le : p ≤ pmax := Finset.le_max' S p hpS
      exact lt_of_le_of_ne hp_le hp_ne
    exact (mem_filter.mp pmax.property).2 hmem_span
  -- Step 2: `Pc.card ≤ m`.
  have hPc_card : Pc.card ≤ m := by
    have h1 := hli_Pc.fintype_card_le_finrank
    rw [Fintype.card_coe, Module.finrank_fin_fun] at h1
    exact h1
  -- Step 3: Every prefix span equals the span of the prefix pivots.
  have hprefix_span : ∀ c : Fin L,
      Mrat.col c ∈ Submodule.span ℚ (Mrat.col '' {p : Fin L | p ∈ Pc ∧ p ≤ c}) := by
    intro c
    obtain ⟨cv, hcv⟩ := c
    induction cv using Nat.strong_induction_on with
    | ind cv ih =>
      let cFin : Fin L := ⟨cv, hcv⟩
      by_cases hcP : cFin ∈ Pc
      · exact Submodule.subset_span ⟨cFin, ⟨hcP, le_rfl⟩, rfl⟩
      · have hc_span : Mrat.col cFin ∈
            Submodule.span ℚ (Mrat.col '' {c' : Fin L | c' < cFin}) := by
          by_contra hnot
          exact hcP (mem_filter.mpr ⟨mem_univ cFin, hnot⟩)
        refine Submodule.span_le.mpr ?_ hc_span
        rintro _ ⟨c', hc'_lt, rfl⟩
        have hc'_mem := ih c'.val hc'_lt c'.isLt
        have hsub_set : {p : Fin L | p ∈ Pc ∧ p ≤ c'} ⊆ {p : Fin L | p ∈ Pc ∧ p ≤ cFin} :=
          fun p hp => ⟨hp.1, le_trans hp.2 (le_of_lt hc'_lt)⟩
        exact Submodule.span_mono (Set.image_mono hsub_set) hc'_mem
  -- Step 4: Find `rowIdx : Pc → Fin m` giving a nonsingular square minor `Arat`.
  let MP : Matrix (Fin m) Pc ℚ := fun i p => Mrat i p.val
  have hMP_rank : MP.rank = Fintype.card Pc := by
    rw [Matrix.rank_eq_finrank_span_cols]
    have hcol_eq : Set.range MP.col = Set.range (fun p : Pc => Mrat.col p.val) := rfl
    rw [hcol_eq, finrank_span_eq_card hli_Pc]
  have hrow_finrank : Module.finrank ℚ (Submodule.span ℚ (Set.range MP.row)) = Fintype.card Pc := by
    rw [← Matrix.rank_eq_finrank_span_row, hMP_rank]
  obtain ⟨κ, a, ha_inj, ha_span, ha_li⟩ := exists_linearIndependent' ℚ MP.row
  let : Fintype κ := Fintype.ofInjective a ha_inj
  have hcard_eq : Fintype.card Pc = Fintype.card κ := by
    have h1 := finrank_span_eq_card ha_li
    rw [ha_span, hrow_finrank] at h1
    exact h1
  let e : Pc ≃ κ := Fintype.equivOfCardEq hcard_eq
  let rowIdx : Pc → Fin m := fun p => a (e p)
  let Aint : Matrix Pc Pc ℤ := fun p q => Mint (rowIdx p) q.val
  let Arat : Matrix Pc Pc ℚ := Aint.map Int.cast
  have hArat_eq : ∀ p q, Arat p q = Mrat (rowIdx p) q.val := fun _ _ => rfl
  have hArat_row_li : LinearIndependent ℚ Arat.row := by
    have hrow_eq : Arat.row = (MP.row ∘ a) ∘ e := by
      funext p q; rfl
    rw [hrow_eq]
    exact ha_li.comp e e.injective
  have hArat_det_ne : Arat.det ≠ 0 := by
    have hcol_T : LinearIndependent ℚ Aratᵀ.col := hArat_row_li
    have hinj_T : Function.Injective Aratᵀ.mulVec := Matrix.mulVec_injective_iff.mpr hcol_T
    have hunit_T : IsUnit Aratᵀ := Matrix.mulVec_injective_iff_isUnit.mp hinj_T
    have hdet_T : IsUnit Aratᵀ.det := (Matrix.isUnit_iff_isUnit_det Aratᵀ).mp hunit_T
    rw [Matrix.det_transpose] at hdet_T
    exact hdet_T.ne_zero
  have hAint_det_eq : (Aint.det : ℚ) = Arat.det := by
    change (Int.castRingHom ℚ) Aint.det = ((Int.castRingHom ℚ).mapMatrix Aint).det
    exact RingHom.map_det (Int.castRingHom ℚ) Aint
  have hd_ne : Aint.det ≠ 0 :=
    fun h0 => hArat_det_ne (by rw [← hAint_det_eq, h0, Int.cast_zero])
  have hd_bound : |Aint.det| ≤ ((L.factorial * 2 ^ (L ^ 2) : ℕ) : ℤ) :=
    abs_det_le_factorial_pow (by rw [Fintype.card_coe]; exact (card_le_univ Pc).trans (by simp))
      Aint (fun p q => hMint_le _ _)
  have hd_dvd_K : Aint.det ∣ (fsK L : ℤ) := by
    have hnat_pos : 0 < Aint.det.natAbs := Int.natAbs_pos.mpr hd_ne
    have hnat_le : Aint.det.natAbs ≤ L.factorial * 2 ^ (L ^ 2) := by
      have h1 : (Aint.det.natAbs : ℤ) = |Aint.det| := Int.natCast_natAbs _
      omega
    have hdvd_nat : Aint.det.natAbs ∣ fsK L := dvd_fsK_of_le hnat_pos hnat_le
    exact Int.natAbs_dvd.mp (Int.ofNat_dvd.mpr hdvd_nat)
  -- Step 5: Map `Pc` back to original levels `P = Pc.image colIdx` and build `Δv` for `tStar ∉ P`.
  let P : Finset (Fin L) := Pc.image colIdx
  refine ⟨P, (card_image_le).trans hPc_card, fun tStar htStar => ?_⟩
  let cStar : Fin L := colIdx tStar
  have hcStar_not : cStar ∉ Pc := fun hmem =>
    htStar (by rw [← hcol_inv tStar]; exact mem_image_of_mem colIdx hmem)
  have hcStar_span : Mrat.col cStar ∈
      Submodule.span ℚ (Mrat.col '' {p : Fin L | p ∈ Pc ∧ p < cStar}) := by
    have h1 := hprefix_span cStar
    have hset : {p : Fin L | p ∈ Pc ∧ p ≤ cStar} = {p : Fin L | p ∈ Pc ∧ p < cStar} := by
      ext p; simp only [Set.mem_ofPred_eq]
      exact ⟨fun ⟨hp, hle⟩ => ⟨hp, lt_of_le_of_ne hle fun h => hcStar_not (h ▸ hp)⟩,
        fun ⟨hp, hlt⟩ => ⟨hp, le_of_lt hlt⟩⟩
    rwa [hset] at h1
  have hex_alpha : ∃ α : Pc → ℚ,
      (∀ p : Pc, ¬ p.val < cStar → α p = 0) ∧
      ∑ p : Pc, α p • Mrat.col p.val = Mrat.col cStar := by
    have hsub : Mrat.col '' {p : Fin L | p ∈ Pc ∧ p < cStar} =
        Set.range (fun p : {p : Pc // p.val < cStar} => Mrat.col p.val.val) := by
      ext v; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range, Subtype.exists]
      exact ⟨fun ⟨p, ⟨hp, hlt⟩, hv⟩ => ⟨p, hp, hlt, hv⟩,
        fun ⟨p, hp, hlt, hv⟩ => ⟨p, ⟨hp, hlt⟩, hv⟩⟩
    rw [hsub, Finsupp.mem_span_range_iff_exists_finsupp] at hcStar_span
    obtain ⟨c, hc⟩ := hcStar_span
    refine ⟨fun p => if h : p.val < cStar then c ⟨p, h⟩ else 0, fun p hnot => by simp [hnot], ?_⟩
    rw [← hc, Finsupp.sum_fintype c (fun i a => a • Mrat.col i.val.val) (fun _ => zero_smul _ _)]
    symm
    calc ∑ x : {p : Pc // p.val < cStar}, c x • Mrat.col x.val.val
        = ∑ p ∈ Finset.univ.filter (fun p : Pc => p.val < cStar),
            (if h : p.val < cStar then c ⟨p, h⟩ else 0) • Mrat.col p.val := by
          rw [← Finset.sum_coe_sort (Finset.univ.filter (fun p : Pc => p.val < cStar))]
          refine Finset.sum_equiv (Equiv.subtypeEquivRight fun p => by simp)
            (fun _ => by simp only [mem_univ])
            (fun x _ => by
              change c x • Mrat.col x.val.val =
                (if h : x.val.val < cStar then c ⟨x.val, h⟩ else 0) • Mrat.col x.val.val
              simp only [x.property, ↓reduceDIte])
      _ = ∑ p : Pc, (if h : p.val < cStar then c ⟨p, h⟩ else 0) • Mrat.col p.val := by
          refine Finset.sum_subset (subset_univ _) fun p _ hp => ?_
          have hnot : ¬ (p.val < cStar) := fun h => hp (mem_filter.mpr ⟨mem_univ p, h⟩)
          simp [hnot]
  obtain ⟨α, hα_supp, hα_sum⟩ := hex_alpha
  let bint : Pc → ℤ := fun p => Mint (rowIdx p) cStar
  let brat : Pc → ℚ := fun p => Mrat (rowIdx p) cStar
  have hmul_alpha : Arat.mulVec α = brat := by
    funext p
    have hrow := congrFun hα_sum (rowIdx p)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply] at hrow
    rw [Matrix.mulVec, dotProduct]
    simpa only [hArat_eq, brat, mul_comm] using hrow
  have hcramer_eq : Arat.det • α = Matrix.cramer Arat brat := by
    have h1 : Arat.mulVec (Matrix.cramer Arat brat) = Arat.det • brat :=
      Matrix.mulVec_cramer Arat brat
    have h2 : Arat.mulVec (Arat.det • α) = Arat.det • brat := by
      rw [Matrix.mulVec_smul, hmul_alpha]
    have hunit : IsUnit Arat :=
      (Matrix.isUnit_iff_isUnit_det Arat).mpr (isUnit_iff_ne_zero.mpr hArat_det_ne)
    exact (Matrix.mulVec_injective_iff_isUnit.mpr hunit) (h2.trans h1.symm)
  let cInt : Pc → ℤ := Matrix.cramer Aint bint
  have hcInt_eq : ∀ p : Pc, (cInt p : ℚ) = (Matrix.cramer Arat brat) p := by
    intro p
    dsimp only [cInt]
    rw [Matrix.cramer_apply, Matrix.cramer_apply]
    have hupd : (Int.castRingHom ℚ).mapMatrix (Aint.updateCol p bint) = Arat.updateCol p brat := by
      ext i j; by_cases h : j = p <;> simp [h, Arat, brat, bint, Mrat]
    rw [← hupd]
    change (Int.castRingHom ℚ) (Aint.updateCol p bint).det =
      ((Int.castRingHom ℚ).mapMatrix (Aint.updateCol p bint)).det
    exact RingHom.map_det (Int.castRingHom ℚ) (Aint.updateCol p bint)
  have hα_cramer : ∀ p : Pc, α p = (cInt p : ℚ) / (Aint.det : ℚ) := by
    intro p
    have hp := congrFun hcramer_eq p
    simp only [Pi.smul_apply, smul_eq_mul, ← hcInt_eq, ← hAint_det_eq] at hp
    have hd_q : (Aint.det : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd_ne
    rw [eq_div_iff hd_q, mul_comm]
    exact hp
  have hcInt_bound : ∀ p : Pc, |cInt p| ≤ (fsK L : ℤ) := by
    intro p
    dsimp only [cInt]
    rw [Matrix.cramer_apply]
    have h1 : |(Aint.updateCol p bint).det| ≤ ((L.factorial * 2 ^ (L ^ 2) : ℕ) : ℤ) :=
      abs_det_le_factorial_pow (by rw [Fintype.card_coe]; exact (card_le_univ Pc).trans (by simp))
        (Aint.updateCol p bint) (fun i j => by
          by_cases hj : j = p
          · subst hj; rw [Matrix.updateCol_self]; exact hMint_le _ _
          · rw [Matrix.updateCol_ne hj]; exact hMint_le _ _)
    exact h1.trans (Int.ofNat_le.mpr (factorial_mul_pow_le_fsK L))
  let Δv : Fin L → ℤ := fun t =>
    if t = tStar then -3 * (fsA L tStar.val : ℤ)
    else if h : colIdx t ∈ Pc ∧ colIdx t < cStar then
      3 * (fsB L : ℤ) ^ (tStar.val + 1) * (fsK L : ℤ) ^ t.val *
        ((fsK L : ℤ) / Aint.det) * cInt ⟨colIdx t, h.1⟩
    else 0
  refine ⟨Δv, by simp [Δv], ?_, ?_⟩
  · intro t htne
    dsimp only [Δv]
    simp only [htne, ↓reduceIte]
    split_ifs with h
    · have hgt : tStar.val < t.val := by
        have hlt : (colIdx t).val < cStar.val := h.2
        dsimp only [colIdx, cStar] at hlt
        omega
      have hdiv_le : |(fsK L : ℤ) / Aint.det| ≤ (fsK L : ℤ) := by
        have h1 : |(fsK L : ℤ) / Aint.det| * |Aint.det| = |(fsK L : ℤ)| := by
          rw [← abs_mul, Int.ediv_mul_cancel hd_dvd_K]
        have h2 : (1 : ℤ) ≤ |Aint.det| := Int.one_le_abs hd_ne
        have h3 : (0 : ℤ) ≤ |(fsK L : ℤ) / Aint.det| := abs_nonneg _
        have h4 : |(fsK L : ℤ)| = (fsK L : ℤ) := abs_of_nonneg (Int.natCast_nonneg _)
        nlinarith
      have hmul_abs :
          |3 * (fsB L : ℤ) ^ (tStar.val + 1) * (fsK L : ℤ) ^ t.val *
              ((fsK L : ℤ) / Aint.det) * cInt ⟨colIdx t, h.1⟩| ≤
            3 * (fsB L : ℤ) ^ (tStar.val + 1) * (fsK L : ℤ) ^ (t.val + 2) := by
        have hK_nonneg : (0 : ℤ) ≤ (fsK L : ℤ) := Int.natCast_nonneg _
        have hB_nonneg : (0 : ℤ) ≤ (fsB L : ℤ) := Int.natCast_nonneg _
        have hc_le := hcInt_bound ⟨colIdx t, h.1⟩
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 3),
          abs_pow, abs_of_nonneg hB_nonneg, abs_pow, abs_of_nonneg hK_nonneg]
        have hprod1 : |(fsK L : ℤ) / Aint.det| * |cInt ⟨colIdx t, h.1⟩| ≤
            (fsK L : ℤ) * (fsK L : ℤ) :=
          mul_le_mul hdiv_le hc_le (abs_nonneg _) hK_nonneg
        have hpow_eq : (fsK L : ℤ) ^ t.val * ((fsK L : ℤ) * (fsK L : ℤ)) =
            (fsK L : ℤ) ^ (t.val + 2) := by ring
        calc 3 * (fsB L : ℤ) ^ (tStar.val + 1) * (fsK L : ℤ) ^ t.val *
                |(fsK L : ℤ) / Aint.det| * |cInt ⟨colIdx t, h.1⟩|
            = 3 * (fsB L : ℤ) ^ (tStar.val + 1) * (fsK L : ℤ) ^ t.val *
                (|(fsK L : ℤ) / Aint.det| * |cInt ⟨colIdx t, h.1⟩|) := by ring
          _ ≤ 3 * (fsB L : ℤ) ^ (tStar.val + 1) * (fsK L : ℤ) ^ t.val *
                ((fsK L : ℤ) * (fsK L : ℤ)) :=
              mul_le_mul_of_nonneg_left hprod1 (by positivity)
          _ = 3 * (fsB L : ℤ) ^ (tStar.val + 1) * (fsK L : ℤ) ^ (t.val + 2) := by
              rw [mul_assoc _ ((fsK L : ℤ) ^ t.val), hpow_eq]
      have hnat_bound : 3 * fsB L ^ (tStar.val + 1) * fsK L ^ (t.val + 2) ≤
          fsA L t.val / (64 * L ^ 2) := by
        rw [Nat.le_div_iff_mul_le (by positivity), fsA_eq_pow_mul_pow]
        have hBpow : fsB L ^ (tStar.val + 1) * fsB L ≤ fsB L ^ (t.val + 1) := by
          rw [← pow_succ]
          exact Nat.pow_le_pow_right (fsB_pos (by omega)) (by omega)
        have hKpow : fsK L ^ (t.val + 2) = fsK L ^ (t.val + 1) * fsK L := by ring
        rw [hKpow]
        have hB_def : 3 * (64 * L ^ 2) * fsK L ≤ fsB L := mul_fsK_le_fsB L
        calc 3 * fsB L ^ (tStar.val + 1) * (fsK L ^ (t.val + 1) * fsK L) * (64 * L ^ 2)
            = fsB L ^ (tStar.val + 1) * (3 * (64 * L ^ 2) * fsK L) * fsK L ^ (t.val + 1) := by
              ring
          _ ≤ fsB L ^ (tStar.val + 1) * fsB L * fsK L ^ (t.val + 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hB_def)
          _ ≤ fsB L ^ (t.val + 1) * fsK L ^ (t.val + 1) :=
              Nat.mul_le_mul_right _ hBpow
      exact hmul_abs.trans (by exact_mod_cast hnat_bound)
    · rw [abs_zero]; exact Int.natCast_nonneg _
  · intro v x hx
    rw [fsFunc_add]
    suffices h0 : fsFunc L Δv x = 0 by rw [h0, add_zero]
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hx
    have hxs_eq : xs[idx] = x := hidx
    have hU_rat : ∀ c : Fin L,
        (fsU L Δv (colIdx c) : ℚ) =
          if c = cStar then -3 * (fsR L tStar.val : ℚ)
          else if h : c ∈ Pc then 3 * (fsR L tStar.val : ℚ) * α ⟨c, h⟩
          else 0 := by
      intro c
      rw [fsU_apply]
      dsimp only [Δv]
      have hteq_iff : colIdx c = tStar ↔ c = cStar := by
        constructor
        · intro h; rw [← hcol_inv c, h]
        · intro h; rw [h]; exact hcol_inv tStar
      by_cases hc : c = cStar
      · have ht : colIdx c = tStar := hteq_iff.mpr hc
        rw [ht]
        simp only [hc, ↓reduceIte]
        have hReq : (fsA L tStar.val : ℚ) * (fsK L : ℚ) ^ (L - 1 - tStar.val) =
            (fsR L tStar.val : ℚ) := by exact_mod_cast fsR_eq tStar.isLt
        push_cast; linarith
      · have ht : colIdx c ≠ tStar := fun h => hc (hteq_iff.mp h)
        simp only [hc, ht, ↓reduceIte, hcol_inv]
        by_cases hP : c ∈ Pc
        · simp only [hP, ↓reduceDIte]
          by_cases hlt : c < cStar
          · simp only [hlt, and_self, ↓reduceDIte]
            rw [hα_cramer ⟨c, hP⟩]
            have hdiv_q : (((fsK L : ℤ) / Aint.det : ℤ) : ℚ) =
                (fsK L : ℚ) / (Aint.det : ℚ) := by
              have hd_q : (Aint.det : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd_ne
              rw [eq_div_iff hd_q]
              exact_mod_cast Int.ediv_mul_cancel hd_dvd_K
            rw [Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_mul,
              Int.cast_pow, Int.cast_pow, Int.cast_pow, Int.cast_natCast, Int.cast_natCast,
              Int.cast_ofNat, hdiv_q]
            have hR_q : (fsR L tStar.val : ℚ) =
                (fsB L : ℚ) ^ (tStar.val + 1) * (fsK L : ℚ) ^ L := by
              rw [fsR_eq_pow_mul_pow]; push_cast; ring
            have hexp : (colIdx c).val + (L - 1 - (colIdx c).val) + 1 = L := by
              have := (colIdx c).isLt; omega
            have hKpow : (fsK L : ℚ) ^ (colIdx c).val * (fsK L : ℚ) *
                (fsK L : ℚ) ^ (L - 1 - (colIdx c).val) = (fsK L : ℚ) ^ L := by
              rw [mul_right_comm, ← pow_add, ← pow_succ, hexp]
            rw [hR_q, ← hKpow]
            ring
          · simp only [hlt, and_false, ↓reduceDIte, hα_supp ⟨c, hP⟩ hlt, mul_zero, zero_mul,
              Int.cast_zero]
        · simp only [hP, false_and, ↓reduceDIte, zero_mul, Int.cast_zero]
    have hsum_q : ∑ t : Fin L, (fsU L Δv t : ℚ) * (-(sawtooth t.val x.val : ℚ)) = 0 := by
      have hbij : ∑ t : Fin L, (fsU L Δv t : ℚ) * (-(sawtooth t.val x.val : ℚ)) =
          ∑ c : Fin L, (fsU L Δv (colIdx c) : ℚ) * Mrat idx c := by
        refine Finset.sum_nbij' colIdx colIdx (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
          (fun t _ => hcol_inv t) (fun c _ => hcol_inv c) (fun t _ => ?_)
        have hM : Mrat idx (colIdx t) = -(sawtooth t.val x.val : ℚ) := by
          dsimp only [Mrat]
          rw [Matrix.map_apply]
          dsimp only [Mint]
          rw [hcol_inv, hxs_eq]; simp
        rw [hcol_inv, hM]
      rw [hbij]
      simp_rw [hU_rat]
      rw [← Finset.add_sum_erase _ _ (mem_univ cStar)]
      simp only [↓reduceIte]
      have hrest_eq : ∑ c ∈ Finset.univ.erase cStar,
          (if c = cStar then -3 * (fsR L tStar.val : ℚ)
          else if h : c ∈ Pc then 3 * (fsR L tStar.val : ℚ) * α ⟨c, h⟩
          else 0) * Mrat idx c =
          3 * (fsR L tStar.val : ℚ) * (∑ p : Pc, α p * Mrat idx p.val) := by
        rw [mul_sum]
        have hPc_sub : Pc ⊆ Finset.univ.erase cStar := fun c hc =>
          mem_erase.mpr ⟨fun heq => hcStar_not (heq ▸ hc), mem_univ c⟩
        rw [← Finset.sum_subset hPc_sub (fun c hc hnot => by
          have hne : c ≠ cStar := (mem_erase.mp hc).1
          simp [hne, hnot])]
        rw [← Finset.sum_coe_sort Pc]
        refine sum_congr rfl fun p _ => ?_
        have hne : p.val ≠ cStar := fun h => hcStar_not (h ▸ p.property)
        simp only [hne, p.property, ↓reduceIte, ↓reduceDIte]
        ring
      rw [hrest_eq]
      have hrow := congrFun hα_sum idx
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply] at hrow
      rw [hrow]
      ring
    rw [fsFunc_apply]
    have hcast : ((∑ t : Fin L, (fsU L Δv t : ℚ) * (-(sawtooth t.val x.val : ℚ)) : ℚ) : ℝ) = 0 := by
      rw [hsum_q, Rat.cast_zero]
    have hcast' : ∑ t : Fin L, (fsU L Δv t : ℝ) * -(sawtooth t.val x.val : ℝ) = 0 := by
      simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_neg, Rat.cast_intCast,
        Rat.cast_natCast] using hcast
    have hneg_eq : (-∑ t : Fin L, (fsU L Δv t : ℝ) * (sawtooth t.val x.val : ℝ)) =
        ∑ t : Fin L, (fsU L Δv t : ℝ) * -(sawtooth t.val x.val : ℝ) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun t _ => by ring
    rw [hneg_eq]
    exact hcast'

/-! ### Core `Ω(log m)` Adaptive Distinguishing Bound -/

/-- Pure real arithmetic combination for the final step of `fs_det_distinguish_bound`. -/
private theorem combine_distinguish_ineq {acc0 accInt bdry sumGood sum1 N T q bnd : ℝ}
    (hN : 0 < N) (hT : 0 < T) (hq : 0 ≤ q)
    (hacc0 : acc0 ≤ accInt + bdry) (hInt_le : accInt ≤ N)
    (hbdry : bdry / N ≤ bnd) (hgood : sumGood ≤ sum1)
    (hdouble : accInt * T ≤ sumGood + accInt * q) :
    acc0 / N - sum1 / N / T ≤ q / T + bnd := by
  have hq_le : accInt * q ≤ q * N := by
    rw [mul_comm q N]; exact mul_le_mul_of_nonneg_right hInt_le hq
  have hP1_ge : accInt / N - q / T ≤ sum1 / N / T := by
    rw [div_div, le_div_iff₀ (mul_pos hN hT)]
    have hmul : (accInt / N - q / T) * (N * T) = accInt * T - q * N := by
      field_simp [hN.ne', hT.ne']
    linarith
  have hacc0_div : acc0 / N ≤ accInt / N + bdry / N := by
    rw [← add_div]; exact div_le_div_of_nonneg_right hacc0 hN.le
  linarith

/-- Core adaptive lower bound on `Fin (2^L + 1)` (`L ≥ 5`): for any deterministic `q`-query
adaptive algorithm `A : DetAlgo (2^L + 1)`, its distinguishing advantage between the convex
uniform box `fsBox0 L` and the far-from-convex uniform mixture `fsBox1 L tStar` (`4 ≤ tStar < L`)
is at most `q / (L - 4) + 1 / (32 * L)`. -/
theorem fs_det_distinguish_bound {L q : ℕ} (hL : 5 ≤ L)
    (A : DetAlgo (2 ^ L + 1)) (hA : A.IsQueryBounded q) :
    let Tstar := (Finset.univ : Finset (Fin L)).filter (fun t => 4 ≤ t.val)
    (((fsBox0 L).filter (fun v => detEval A (fsFunc L v) = true)).card : ℝ) /
        ((fsBox0 L).card : ℝ) -
      (∑ tStar ∈ Tstar,
        (((fsBox1 L tStar).filter (fun v => detEval A (fsFunc L v) = true)).card : ℝ) /
          ((fsBox0 L).card : ℝ)) / (Tstar.card : ℝ) ≤
      (q : ℝ) / ((L - 4 : ℕ) : ℝ) + 1 / (32 * (L : ℝ)) := by
  classical
  intro Tstar
  have hTcard : Tstar.card = L - 4 := by
    have h1 : Tstar = Finset.univ.filter (fun t : Fin L => 4 ≤ t.val ∧ t.val < L) := by
      ext t; simp [Tstar]
    rw [h1, card_filter_Ico_fin le_rfl]
  have hTpos : (0 : ℝ) < (Tstar.card : ℝ) := by
    rw [hTcard]; exact_mod_cast (by omega : 0 < L - 4)
  have hNpos : (0 : ℝ) < ((fsBox0 L).card : ℝ) := by exact_mod_cast fsBox0_card_pos (by omega)
  let δ : ℕ → ℕ := fun t => fsA L t / (64 * L ^ 2)
  let IntBox : Finset (Fin L → ℤ) := Fintype.piFinset fun t : Fin L =>
    Finset.Ico ((fsA L t.val + δ t.val : ℕ) : ℤ) ((2 * fsA L t.val - δ t.val : ℕ) : ℤ)
  have hδ_lt : ∀ t : Fin L, 2 * δ t.val ≤ fsA L t.val := by
    intro t
    have h1 := Nat.div_mul_le_self (fsA L t.val) (64 * L ^ 2)
    have h2 : 2 ≤ 64 * L ^ 2 := by nlinarith
    have h3 : 2 * δ t.val ≤ δ t.val * (64 * L ^ 2) := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ h2
    exact le_trans h3 h1
  have hInt_sub : IntBox ⊆ fsBox0 L := by
    intro v hv
    rw [mem_fsBox0_iff]
    intro t
    have hvt := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hv t)
    have hdt := hδ_lt t
    omega
  -- Union bound: `|(fsBox0 L) \ IntBox| / |fsBox0 L| ≤ 1 / (32 * L)`.
  have hBdry_le : (((fsBox0 L \ IntBox).card : ℝ) / ((fsBox0 L).card : ℝ)) ≤
      1 / (32 * (L : ℝ)) := by
    let BadCoord : Fin L → Finset (Fin L → ℤ) := fun t =>
      (fsBox0 L).filter (fun v =>
        v t < ((fsA L t.val + δ t.val : ℕ) : ℤ) ∨
        ((2 * fsA L t.val - δ t.val : ℕ) : ℤ) ≤ v t)
    have hsub_bdry : fsBox0 L \ IntBox ⊆ Finset.univ.biUnion BadCoord := by
      intro v hv
      obtain ⟨hv0, hvnot⟩ := mem_sdiff.mp hv
      rw [mem_biUnion]
      by_contra hall
      push Not at hall
      apply hvnot
      rw [Fintype.mem_piFinset]
      intro t
      have ht := hall t (mem_univ t)
      rw [mem_filter] at ht
      push Not at ht
      have ht' := ht hv0
      exact Finset.mem_Ico.mpr ⟨ht'.1, ht'.2⟩
    have hBadCoord_card : ∀ t : Fin L,
        ((BadCoord t).card : ℝ) ≤ ((fsBox0 L).card : ℝ) / (32 * (L : ℝ) ^ 2) := by
      intro t
      have hcoord_eq : BadCoord t = Fintype.piFinset (fun s : Fin L =>
          if s = t then
            (Finset.Ico (fsA L s.val : ℤ) (2 * (fsA L s.val : ℤ))).filter (fun z =>
              z < ((fsA L s.val + δ s.val : ℕ) : ℤ) ∨
              ((2 * fsA L s.val - δ s.val : ℕ) : ℤ) ≤ z)
          else Finset.Ico (fsA L s.val : ℤ) (2 * (fsA L s.val : ℤ))) := by
        ext v
        simp only [BadCoord, mem_filter, mem_fsBox0_iff, Fintype.mem_piFinset]
        constructor
        · rintro ⟨hv0, hbad⟩ s
          split_ifs with hs
          · subst hs; exact mem_filter.mpr ⟨Finset.mem_Ico.mpr (hv0 s), hbad⟩
          · exact Finset.mem_Ico.mpr (hv0 s)
        · intro h
          refine ⟨fun s => ?_, ?_⟩
          · have hs := h s; split_ifs at hs
            · exact Finset.mem_Ico.mp (mem_filter.mp hs).1
            · exact Finset.mem_Ico.mp hs
          · have ht := h t; simp only [↓reduceIte] at ht
            exact (mem_filter.mp ht).2
      have hfilt_le : ((Finset.Ico (fsA L t.val : ℤ) (2 * (fsA L t.val : ℤ))).filter (fun z =>
          z < ((fsA L t.val + δ t.val : ℕ) : ℤ) ∨
          ((2 * fsA L t.val - δ t.val : ℕ) : ℤ) ≤ z)).card ≤ 2 * δ t.val := by
        have hsub2 : (Finset.Ico (fsA L t.val : ℤ) (2 * (fsA L t.val : ℤ))).filter (fun z =>
            z < ((fsA L t.val + δ t.val : ℕ) : ℤ) ∨
            ((2 * fsA L t.val - δ t.val : ℕ) : ℤ) ≤ z) ⊆
            Finset.Ico (fsA L t.val : ℤ) ((fsA L t.val + δ t.val : ℕ) : ℤ) ∪
            Finset.Ico ((2 * fsA L t.val - δ t.val : ℕ) : ℤ) (2 * (fsA L t.val : ℤ)) := by
          intro z hz
          obtain ⟨hzI, hdisj⟩ := mem_filter.mp hz
          obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hzI
          rw [mem_union, Finset.mem_Ico, Finset.mem_Ico]
          rcases hdisj with h1 | h2
          · left; exact ⟨hlo, h1⟩
          · right; exact ⟨h2, hhi⟩
        have hc1 : (Finset.Ico (fsA L t.val : ℤ) ((fsA L t.val + δ t.val : ℕ) : ℤ)).card =
            δ t.val := by
          rw [Int.card_Ico]; omega
        have hc2 : (Finset.Ico ((2 * fsA L t.val - δ t.val : ℕ) : ℤ)
            (2 * (fsA L t.val : ℤ))).card = δ t.val := by
          have hdt := hδ_lt t
          rw [Int.card_Ico]; omega
        exact (card_le_card hsub2).trans ((card_union_le _ _).trans (by omega))
      have hcard_mul : (BadCoord t).card * (32 * L ^ 2) ≤ (fsBox0 L).card := by
        rw [hcoord_eq, Fintype.card_piFinset, fsBox0_card]
        rw [← Finset.mul_prod_erase _ _ (mem_univ t)]
        conv_rhs => rw [← Finset.mul_prod_erase _ _ (mem_univ t)]
        simp only [↓reduceIte]
        have hother : ∏ s ∈ Finset.univ.erase t,
            (if s = t then
              (Finset.Ico (fsA L s.val : ℤ) (2 * (fsA L s.val : ℤ))).filter (fun z =>
                z < ((fsA L s.val + δ s.val : ℕ) : ℤ) ∨
                ((2 * fsA L s.val - δ s.val : ℕ) : ℤ) ≤ z)
            else Finset.Ico (fsA L s.val : ℤ) (2 * (fsA L s.val : ℤ))).card =
            ∏ s ∈ Finset.univ.erase t, fsA L s.val := by
          refine prod_congr rfl fun s hs => ?_
          have hne : s ≠ t := (mem_erase.mp hs).1
          simp only [hne, ↓reduceIte, Int.card_Ico]
          have : 2 * (fsA L s.val : ℤ) - (fsA L s.val : ℤ) = (fsA L s.val : ℤ) := by ring
          rw [this, Int.toNat_natCast]
        rw [hother, mul_right_comm]
        refine Nat.mul_le_mul_right _ ?_
        have hdiv := Nat.div_mul_le_self (fsA L t.val) (64 * L ^ 2)
        have h2 : (2 * δ t.val) * (32 * L ^ 2) = δ t.val * (64 * L ^ 2) := by ring
        calc _ * (32 * L ^ 2) ≤ (2 * δ t.val) * (32 * L ^ 2) := Nat.mul_le_mul_right _ hfilt_le
          _ = δ t.val * (64 * L ^ 2) := h2
          _ ≤ fsA L t.val := hdiv
      have hpos32 : (0 : ℝ) < 32 * (L : ℝ) ^ 2 := by positivity
      rw [le_div_iff₀ hpos32]
      have hcast : ((BadCoord t).card : ℝ) * (32 * (L : ℝ) ^ 2) ≤ ((fsBox0 L).card : ℝ) := by
        have h1 : (((BadCoord t).card * (32 * L ^ 2) : ℕ) : ℝ) ≤ ((fsBox0 L).card : ℝ) := by
          exact_mod_cast hcard_mul
        push_cast at h1; exact h1
      exact hcast
    have hsum_bdry : ((fsBox0 L \ IntBox).card : ℝ) ≤
        ((fsBox0 L).card : ℝ) / (32 * (L : ℝ)) := by
      calc ((fsBox0 L \ IntBox).card : ℝ)
          ≤ ((Finset.univ.biUnion BadCoord).card : ℝ) := by exact_mod_cast card_le_card hsub_bdry
        _ ≤ ∑ t : Fin L, ((BadCoord t).card : ℝ) := by
            have h1 : (Finset.univ.biUnion BadCoord).card ≤ ∑ t : Fin L, (BadCoord t).card :=
              card_biUnion_le
            exact_mod_cast h1
        _ ≤ ∑ _t : Fin L, ((fsBox0 L).card : ℝ) / (32 * (L : ℝ) ^ 2) :=
            sum_le_sum fun t _ => hBadCoord_card t
        _ = (L : ℝ) * (((fsBox0 L).card : ℝ) / (32 * (L : ℝ) ^ 2)) := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ((fsBox0 L).card : ℝ) / (32 * (L : ℝ)) := by
            have hL_ne : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
            field_simp [hL_ne]
    rw [div_le_iff₀ hNpos]
    calc ((fsBox0 L \ IntBox).card : ℝ) ≤ ((fsBox0 L).card : ℝ) / (32 * (L : ℝ)) := hsum_bdry
      _ = 1 / (32 * (L : ℝ)) * ((fsBox0 L).card : ℝ) := by ring
  let piv : List (Fin (2 ^ L + 1)) → Finset (Fin L) :=
    fun xs => (exists_cramer_shift hL xs).choose
  have hpiv_card : ∀ xs, (piv xs).card ≤ xs.length :=
    fun xs => (exists_cramer_shift hL xs).choose_spec.1
  have hpiv_shift : ∀ xs (tStar : Fin L), tStar ∉ piv xs →
      ∃ Δv : Fin L → ℤ,
        Δv tStar = -3 * (fsA L tStar.val : ℤ) ∧
        (∀ t : Fin L, t ≠ tStar → |Δv t| ≤ (δ t.val : ℤ)) ∧
        (∀ (v : Fin L → ℤ), ∀ x ∈ xs, fsFunc L (v + Δv) x = fsFunc L v x) :=
    fun xs tStar hnot => (exists_cramer_shift hL xs).choose_spec.2 tStar hnot
  let Acc0 := (fsBox0 L).filter (fun v => detEval A (fsFunc L v) = true)
  let AccInt := IntBox.filter (fun v => detEval A (fsFunc L v) = true)
  let GoodFor : Fin L → Finset (Fin L → ℤ) := fun tStar =>
    AccInt.filter (fun v => tStar ∉ piv (runQueries A (fsFunc L v)))
  have hinj_count : ∀ tStar ∈ Tstar,
      (GoodFor tStar).card ≤
        ((fsBox1 L tStar).filter (fun v => detEval A (fsFunc L v) = true)).card := by
    intro tStar _
    let Φ : (Fin L → ℤ) → (Fin L → ℤ) := fun v =>
      if h : tStar ∉ piv (runQueries A (fsFunc L v)) then
        v + (hpiv_shift (runQueries A (fsFunc L v)) tStar h).choose
      else v
    have hΦ_trace : ∀ v ∈ GoodFor tStar,
        runQueries A (fsFunc L (Φ v)) = runQueries A (fsFunc L v) ∧
        detEval A (fsFunc L (Φ v)) = detEval A (fsFunc L v) := by
      intro v hv
      have hnot : tStar ∉ piv (runQueries A (fsFunc L v)) := (mem_filter.mp hv).2
      dsimp only [Φ]
      rw [dite_eq_left_of_eq_true (eq_true hnot)]
      have hinv := (hpiv_shift (runQueries A (fsFunc L v)) tStar hnot).choose_spec.2.2 v
      exact runQueries_eq_and_detEval_eq_of_eq_on_runQueries A hinv
    have hΦ_maps : ∀ v ∈ GoodFor tStar,
        Φ v ∈ (fsBox1 L tStar).filter (fun w => detEval A (fsFunc L w) = true) := by
      intro v hv
      have hv_accInt := (mem_filter.mp hv).1
      have hv_int := (mem_filter.mp hv_accInt).1
      have hv_det := (mem_filter.mp hv_accInt).2
      have hnot : tStar ∉ piv (runQueries A (fsFunc L v)) := (mem_filter.mp hv).2
      have htr := (hΦ_trace v hv).2
      rw [mem_filter]
      refine ⟨?_, by rw [htr, hv_det]⟩
      dsimp only [Φ]
      rw [dite_eq_left_of_eq_true (eq_true hnot)]
      have hspec := (hpiv_shift (runQueries A (fsFunc L v)) tStar hnot).choose_spec
      rw [mem_fsBox1_iff]
      intro t
      have hvt := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hv_int t)
      have hdt := hδ_lt t
      simp only [Pi.add_apply]
      split_ifs with ht_eq
      · subst ht_eq
        rw [hspec.1]; omega
      · have hbd := abs_le.mp (hspec.2.1 t ht_eq)
        omega
    have hΦ_inj : Set.InjOn Φ (GoodFor tStar : Set (Fin L → ℤ)) := by
      intro v1 hv1 v2 hv2 heq
      have hnot1 : tStar ∉ piv (runQueries A (fsFunc L v1)) := (mem_filter.mp hv1).2
      have hnot2 : tStar ∉ piv (runQueries A (fsFunc L v2)) := (mem_filter.mp hv2).2
      have htr1 := (hΦ_trace v1 hv1).1
      have htr2 := (hΦ_trace v2 hv2).1
      have hq_eq : runQueries A (fsFunc L v1) = runQueries A (fsFunc L v2) := by
        rw [← htr1, ← htr2, heq]
      dsimp only [Φ] at heq
      rw [dite_eq_left_of_eq_true (eq_true hnot1), dite_eq_left_of_eq_true (eq_true hnot2)] at heq
      have hΔ_eq : (hpiv_shift (runQueries A (fsFunc L v1)) tStar hnot1).choose =
          (hpiv_shift (runQueries A (fsFunc L v2)) tStar hnot2).choose := by
        have aux : ∀ (xs1 xs2 : List (Fin (2 ^ L + 1))) (h1 : tStar ∉ piv xs1)
            (h2 : tStar ∉ piv xs2), xs1 = xs2 →
            (hpiv_shift xs1 tStar h1).choose = (hpiv_shift xs2 tStar h2).choose := by
          rintro xs _ h1 h2 rfl; rfl
        exact aux _ _ hnot1 hnot2 hq_eq
      rw [hΔ_eq] at heq
      exact add_right_cancel heq
    calc (GoodFor tStar).card = ((GoodFor tStar).image Φ).card :=
          (card_image_of_injOn hΦ_inj).symm
      _ ≤ ((fsBox1 L tStar).filter (fun w => detEval A (fsFunc L w) = true)).card :=
          card_le_card fun w hw => by
            obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
            exact hΦ_maps v hv
  have hdouble : ∑ tStar ∈ Tstar, (GoodFor tStar).card + AccInt.card * q ≥
      AccInt.card * Tstar.card := by
    have hswap : ∑ tStar ∈ Tstar, (GoodFor tStar).card =
        ∑ v ∈ AccInt,
          (Tstar.filter (fun tStar => tStar ∉ piv (runQueries A (fsFunc L v)))).card := by
      simp_rw [GoodFor, card_filter]
      rw [sum_comm]
    rw [hswap]
    have hper_v : ∀ v ∈ AccInt,
        Tstar.card ≤
          (Tstar.filter (fun tStar => tStar ∉ piv (runQueries A (fsFunc L v)))).card + q := by
      intro v _
      have hsplit : Tstar.card =
          (Tstar.filter (fun tStar => tStar ∉ piv (runQueries A (fsFunc L v)))).card +
          (Tstar.filter (fun tStar => tStar ∈ piv (runQueries A (fsFunc L v)))).card := by
        rw [add_comm]
        exact (Finset.card_filter_add_card_filter_not _).symm
      have hpiv_le :
          (Tstar.filter (fun tStar => tStar ∈ piv (runQueries A (fsFunc L v)))).card ≤ q := by
        calc (Tstar.filter (fun tStar => tStar ∈ piv (runQueries A (fsFunc L v)))).card
            ≤ (piv (runQueries A (fsFunc L v))).card :=
              card_le_card fun t ht => (mem_filter.mp ht).2
          _ ≤ (runQueries A (fsFunc L v)).length := hpiv_card _
          _ ≤ q := runQueries_length_le hA _
      omega
    calc AccInt.card * Tstar.card = ∑ _v ∈ AccInt, Tstar.card := by
            rw [sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ AccInt,
            ((Tstar.filter (fun tStar => tStar ∉ piv (runQueries A (fsFunc L v)))).card + q) :=
          sum_le_sum hper_v
      _ = (∑ v ∈ AccInt,
            (Tstar.filter (fun tStar => tStar ∉ piv (runQueries A (fsFunc L v)))).card) +
          AccInt.card * q := by rw [sum_add_distrib, sum_const, smul_eq_mul]
  have hAcc0_le : Acc0.card ≤ AccInt.card + (fsBox0 L \ IntBox).card := by
    have hsub : Acc0 ⊆ AccInt ∪ (fsBox0 L \ IntBox) := by
      intro v hv
      obtain ⟨hv0, hdet⟩ := mem_filter.mp hv
      rw [mem_union]
      by_cases hvI : v ∈ IntBox
      · left; exact mem_filter.mpr ⟨hvI, hdet⟩
      · right; exact mem_sdiff.mpr ⟨hv0, hvI⟩
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hAccInt_le_box : (AccInt.card : ℝ) ≤ ((fsBox0 L).card : ℝ) := by
    exact_mod_cast (card_filter_le IntBox _).trans (card_le_card hInt_sub)
  have hsum_inj :
      (∑ tStar ∈ Tstar, ((GoodFor tStar).card : ℝ)) ≤
        ∑ tStar ∈ Tstar,
          (((fsBox1 L tStar).filter (fun v => detEval A (fsFunc L v) = true)).card : ℝ) :=
    sum_le_sum fun tStar ht => by exact_mod_cast hinj_count tStar ht
  have hdouble_r :
      (AccInt.card : ℝ) * (Tstar.card : ℝ) ≤
        (∑ tStar ∈ Tstar, ((GoodFor tStar).card : ℝ)) + (AccInt.card : ℝ) * (q : ℝ) := by
    have h1 : ((AccInt.card * Tstar.card : ℕ) : ℝ) ≤
        (((∑ tStar ∈ Tstar, (GoodFor tStar).card) + AccInt.card * q : ℕ) : ℝ) := by
      exact_mod_cast hdouble
    push_cast at h1; exact h1
  have hAcc0_r : (Acc0.card : ℝ) ≤ (AccInt.card : ℝ) + ((fsBox0 L \ IntBox).card : ℝ) := by
    exact_mod_cast hAcc0_le
  have hsum_div :
      (∑ tStar ∈ Tstar,
        (((fsBox1 L tStar).filter (fun v => detEval A (fsFunc L v) = true)).card : ℝ) /
          ((fsBox0 L).card : ℝ)) =
      (∑ tStar ∈ Tstar,
        (((fsBox1 L tStar).filter (fun v => detEval A (fsFunc L v) = true)).card : ℝ)) /
        ((fsBox0 L).card : ℝ) := by
    rw [Finset.sum_div]
  rw [hsum_div]
  have hres := combine_distinguish_ineq hNpos hTpos (Nat.cast_nonneg q) hAcc0_r hAccInt_le_box
    hBdry_le hsum_inj hdouble_r
  simpa only [hTcard] using hres

end Papers.arxiv_2110_13012
