module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Hofman, Jakub Różycki, "Linear
   equations for unordered data vectors in $[D]^k\to{}Z^d$", arXiv:2109.03025,
   https://arxiv.org/abs/2109.03025, DOI: https://doi.org/10.46298/lmcs-18(4:11)2022. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03025.Defs
public import Papers.arxiv_2109_03025.PottierCone
public import Papers.arxiv_2109_03025.Pottier
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reversibility, smoothing, and Theorem 11.13 (`thm:prob2aux`)

Formalization of the second half of Section 11 of arXiv:2109.03025:
* Definition 11.4 (`IsReversible`), rational-cone characterization (`isReversible_iff_ratNonneg`),
  and Lemma 11.5 (`lem_bound_non_rev`).
* Definition 11.8 (`DataVec.smooth`), Lemma 11.9 (`lem_smoothing`), and Lemma 11.10
  (`lem_reversibility_characterisation`).
* Lemma 11.12 (`lem_bounded_data_solutions`), `nSums_permClosure_reversible_eq_zSums`, and
  Theorem 11.13 (`thm_prob2aux`, `thm_prob2aux_zSums`).
-/

public section

namespace Papers.arxiv_2109_03025

open scoped BigOperators

/-! ### Reversibility and Lemma 11.5 (`lem:bound-non-rev`) -/

/-- Rational-cone characterization of reversibility (used in Corollary 11.11 `cor:fast test`):
for a finite set `U ⊆ ℤ^d` and `x ∈ U`, `x` is reversible in `U` if and only if `-x` is a
nonnegative rational combination of elements of `U`. -/
theorem isReversible_iff_ratNonneg {d : ℕ} (U : Finset (Fin d → ℤ)) {x : Fin d → ℤ} (hx : x ∈ U) :
    IsReversible (U : Set (Fin d → ℤ)) x ↔
      ∃ q : ↥U → ℚ, (∀ u, 0 ≤ q u) ∧
        ∑ u : ↥U, q u • (fun i => (u.1 i : ℚ)) = -(fun i => (x i : ℚ)) := by
  constructor
  · intro hneg
    have hnat : ∀ v ∈ nSums (U : Set (Fin d → ℤ)),
        ∃ c : ↥U → ℕ, ∑ u : ↥U, (c u : ℤ) • u.1 = v := by
      intro v hv
      induction hv using AddSubmonoid.closure_induction with
      | mem w hw =>
        refine ⟨fun u => if u = ⟨w, hw⟩ then 1 else 0, ?_⟩
        simp
      | zero => exact ⟨0, by simp⟩
      | add a b _ _ iha ihb =>
        obtain ⟨ca, hca⟩ := iha
        obtain ⟨cb, hcb⟩ := ihb
        refine ⟨fun u => ca u + cb u, ?_⟩
        simp only [Nat.cast_add, add_smul, Finset.sum_add_distrib, hca, hcb]
    obtain ⟨c, hc⟩ := hnat (-x) hneg
    refine ⟨fun u => (c u : ℚ), fun u => Nat.cast_nonneg _, ?_⟩
    funext i
    have hi := congrFun hc i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at hi
    have hcast : ((∑ u : ↥U, (c u : ℤ) * u.1 i : ℤ) : ℚ) = -(x i : ℚ) := by
      exact_mod_cast hi
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hcast
  · rintro ⟨q, hq0, hqsum⟩
    let D : ℕ := ∏ u : ↥U, (q u).den
    have hDpos : 0 < D :=
      Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun u _ => (q u).den_nz)
    let c : ↥U → ℕ := fun u => ((D : ℚ) * q u).num.toNat
    have hc_cast : ∀ u : ↥U, (c u : ℚ) = (D : ℚ) * q u := by
      intro u
      have hden_dvd : (q u).den ∣ D := Finset.dvd_prod_of_mem (fun v : ↥U => (q v).den)
        (Finset.mem_univ u)
      obtain ⟨k, hk⟩ := hden_dvd
      have hrat : (D : ℚ) * q u = ((k : ℤ) * (q u).num : ℤ) := by
        rw [hk, Nat.cast_mul, mul_comm ((q u).den : ℚ), mul_assoc, Rat.den_mul_eq_num]
        push_cast; ring
      have hnn : 0 ≤ (D : ℚ) * q u := mul_nonneg (Nat.cast_nonneg D) (hq0 u)
      have hnum_nn : 0 ≤ ((D : ℚ) * q u).num := Rat.num_nonneg.mpr hnn
      have hden_eq1 : ((D : ℚ) * q u).den = 1 := by
        rw [hrat]; exact Rat.den_intCast _
      have hcast1 : (c u : ℚ) = (((D : ℚ) * q u).num : ℚ) := by
        simp only [c]; exact_mod_cast Int.toNat_of_nonneg hnum_nn
      rw [hcast1]
      have hnd := Rat.num_div_den ((D : ℚ) * q u)
      rw [hden_eq1, Nat.cast_one, div_one] at hnd
      exact hnd
    have hsumD : ∑ u : ↥U, (c u : ℤ) • u.1 = -(D : ℤ) • x := by
      funext i
      have hi : ((∑ u : ↥U, (c u : ℤ) * u.1 i : ℤ) : ℚ) = -((D : ℤ) * x i : ℤ) := by
        have h1 := congrFun hqsum i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at h1
        push_cast
        calc ∑ u : ↥U, (c u : ℚ) * (u.1 i : ℚ)
            = ∑ u : ↥U, (D : ℚ) * (q u * (u.1 i : ℚ)) := by
                refine Finset.sum_congr rfl fun u _ => by rw [hc_cast u, mul_assoc]
          _ = (D : ℚ) * ∑ u : ↥U, q u * (u.1 i : ℚ) := (Finset.mul_sum _ _ _).symm
          _ = (D : ℚ) * -(x i : ℚ) := by rw [h1]
          _ = -((D : ℚ) * (x i : ℚ)) := by ring
      have : ∑ u : ↥U, (c u : ℤ) * u.1 i = -(D : ℤ) * x i := by
        have : ((∑ u : ↥U, (c u : ℤ) * u.1 i : ℤ) : ℚ) = ((-(D : ℤ) * x i : ℤ) : ℚ) := by
          simpa [neg_mul] using hi
        exact_mod_cast this
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    have hDneg_mem : -(D : ℤ) • x ∈ nSums (U : Set (Fin d → ℤ)) := by
      rw [← hsumD]
      refine sum_mem_nSums fun u _ => ?_
      have : (c u : ℤ) • u.1 = c u • u.1 := by ext i; simp
      rw [this]
      exact nsmul_mem_nSums (mem_nSums_of_mem u.2) (c u)
    have hD1_mem : (D - 1) • x ∈ nSums (U : Set (Fin d → ℤ)) :=
      nsmul_mem_nSums (mem_nSums_of_mem hx) (D - 1)
    have hneg_eq : -x = -(D : ℤ) • x + (D - 1) • x := by
      funext i
      simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply]
      simp only [smul_eq_mul, nsmul_eq_mul]
      have hD1 : ((D - 1 : ℕ) : ℤ) = (D : ℤ) - 1 := Int.ofNat_sub hDpos
      rw [hD1]; ring
    rw [IsReversible, hneg_eq]
    exact add_mem_nSums hDneg_mem hD1_mem

/-- **Lemma 11.5 (`lem:bound-non-rev`)**: Let `U₁, U₂ ⊆ ℤ^d` be finite sets of vectors such that
every `w ∈ U₂` is nonreversible in `U = U₁ ∪ U₂`. For any nonnegative integer decomposition
`y = ∑ v ∈ U₁, a v • v + ∑ w ∈ U₂, b w • w`,
`∑ w ∈ U₂, b w ≤ |U₂| · (‖U‖_{1,∞} + ‖y‖_∞ + 2)^(d + |U|)`. -/
theorem lem_bound_non_rev {d : ℕ} [DecidableEq (Fin d → ℤ)]
    (U₁ U₂ : Finset (Fin d → ℤ))
    (hnonrev : ∀ w ∈ U₂, ¬ IsReversible ((U₁ ∪ U₂ : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) w)
    (y : Fin d → ℤ) (a b : (Fin d → ℤ) → ℕ)
    (hy : y = (∑ v ∈ U₁, (a v : ℤ) • v) + (∑ w ∈ U₂, (b w : ℤ) • w)) :
    ∑ w ∈ U₂, b w ≤
      U₂.card * (familyL1InfNorm (U₁ ∪ U₂) + infNorm y + 2) ^ (d + (U₁ ∪ U₂).card) := by
  let U : Finset (Fin d → ℤ) := U₁ ∪ U₂
  let m : ℕ := U.card
  let eU : Fin m ≃ ↥U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  let M : Matrix (Fin d) (Fin m) ℤ := Matrix.of fun i j => (eU j).1 i
  let x : Fin m → ℕ := fun j =>
    (if (eU j).1 ∈ U₁ then a (eU j).1 else 0) + (if (eU j).1 ∈ U₂ then b (eU j).1 else 0)
  have hx_sol : x ∈ natSolSet M y := by
    funext i
    rw [hy]
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ j : Fin m, (eU j).1 i * (x j : ℤ) =
        ∑ u ∈ U, u i *
          ((if u ∈ U₁ then (a u : ℤ) else 0) + (if u ∈ U₂ then (b u : ℤ) else 0)) := by
      refine Finset.sum_bij (fun j _ => (eU j).1) ?_ ?_ ?_ ?_
      · intro j _; exact (eU j).2
      · intro j₁ _ j₂ _ h; exact eU.injective (Subtype.ext h)
      · intro u hu; exact ⟨eU.symm ⟨u, hu⟩, Finset.mem_univ _, by simp⟩
      · intro j _
        simp only [x, Nat.cast_add]
        congr 1; split_ifs <;> simp
    rw [hsum]
    have hsplit : ∑ u ∈ U, u i * ((if u ∈ U₁ then (a u : ℤ) else 0) +
          (if u ∈ U₂ then (b u : ℤ) else 0)) =
        (∑ u ∈ U, if u ∈ U₁ then (a u : ℤ) * u i else 0) +
        (∑ u ∈ U, if u ∈ U₂ then (b u : ℤ) * u i else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs <;> ring
    rw [hsplit]
    congr 1
    · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr Finset.subset_union_left]
    · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr Finset.subset_union_right]
  obtain ⟨B, P, hEq, _, hP_sol, hB_bound, _⟩ := lem_Pottier M y
  rw [hEq] at hx_sol
  rcases hx_sol with ⟨b₀, hb₀B, q, hqP, hxq⟩
  -- Every period `p ∈ P` vanishes on all coordinates in `U₂`
  have hP_zero_U₂ : ∀ p ∈ P, ∀ j : Fin m, (eU j).1 ∈ U₂ → p j = 0 := by
    intro p hp j hjU₂
    by_contra hpj_ne
    have hpj_pos : 0 < p j := Nat.pos_of_ne_zero hpj_ne
    apply hnonrev (eU j).1 hjU₂
    have hsum0 : ∑ k : Fin m, (p k : ℤ) • (eU k).1 = 0 := by
      funext i
      have hi := congrFun (hP_sol p hp).2 i
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply] at hi
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hi]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hneg : -(eU j).1 =
        ((p j - 1) • (eU j).1) + ∑ k ∈ Finset.univ.erase j, p k • (eU k).1 := by
      funext i
      have hi := congrFun hsum0 i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hi
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply,
        Pi.zero_apply] at hi ⊢
      simp only [smul_eq_mul, nsmul_eq_mul] at hi ⊢
      have hpj1 : ((p j - 1 : ℕ) : ℤ) = (p j : ℤ) - 1 := Int.ofNat_sub hpj_pos
      rw [hpj1]
      linarith
    rw [IsReversible, hneg]
    exact add_mem_nSums (nsmul_mem_nSums (mem_nSums_of_mem (eU j).2) (p j - 1))
      (sum_mem_nSums fun k _ => nsmul_mem_nSums (mem_nSums_of_mem (eU k).2) (p k))
  have hq_zero_U₂ : ∀ q' ∈ nSums (P : Set (Fin m → ℕ)), ∀ j : Fin m, (eU j).1 ∈ U₂ → q' j = 0 := by
    intro q' hq'
    induction hq' using AddSubmonoid.closure_induction with
    | mem p hp => exact hP_zero_U₂ p hp
    | zero => intro _ _; rfl
    | add u v _ _ ihu ihv =>
      intro j hj; simp [ihu j hj, ihv j hj]
  have hMnorm : matrixL1InfNorm M ≤ familyL1InfNorm U := by
    refine Finset.sup_le fun j _ => ?_
    exact Finset.le_sup (f := l1Norm) (eU j).2
  calc ∑ w ∈ U₂, b w
      ≤ ∑ w ∈ U₂, infNormNat b₀ := by
          refine Finset.sum_le_sum fun w hw => ?_
          let j : Fin m := eU.symm ⟨w, Finset.mem_union_right U₁ hw⟩
          have hjw : (eU j).1 = w := by simp [j]
          have hxj : x j = b₀ j := by
            have h := congrFun hxq j
            simp only [Pi.add_apply] at h
            rw [hq_zero_U₂ q hqP j (hjw.symm ▸ hw), add_zero] at h
            exact h
          have hbw : b w ≤ x j := by simp [x, hjw, hw]
          exact hbw.trans (hxj ▸ le_infNormNat b₀ j)
    _ = U₂.card * infNormNat b₀ := by simp
    _ ≤ U₂.card * familyInfNormNat B :=
          Nat.mul_le_mul_left _ (Finset.le_sup (f := infNormNat) hb₀B)
    _ ≤ U₂.card * (matrixL1InfNorm M + infNorm y + 2) ^ (d + m) :=
          Nat.mul_le_mul_left _ hB_bound
    _ ≤ U₂.card * (familyL1InfNorm U + infNorm y + 2) ^ (d + U.card) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

/-! ### Smoothing, reversibility characterization, and Theorem 11.13 (`thm:prob2aux`) -/

/-- Reversibility of a data vector `y` in `Perm(I)` (Section 11, p. 3418). -/
@[expose] def DataVec.IsReversible {D : Type*} {k d : ℕ}
    (I : Set (DataVec D k d)) (y : DataVec D k d) : Prop :=
  y ∈ I ∧ -y ∈ nSums (DataVec.permClosure I)

theorem DataVec.isReversible_iff {D : Type*} {k d : ℕ}
    {I : Set (DataVec D k d)} {y : DataVec D k d} :
    DataVec.IsReversible I y ↔ y ∈ I ∧ -y ∈ nSums (DataVec.permClosure I) := Iff.rfl

/-- Definition 11.8 (`def:smooth`): the smoothing operator
`smooth S v = ∑_{π ∈ Sym(S)} v ∘ π` summing over all data permutations fixing `D \ S`. -/
@[expose] noncomputable def DataVec.smooth {D : Type*} [DecidableEq D] {k d : ℕ}
    (S : Finset D) (v : DataVec D k d) : DataVec D k d :=
  ∑ σ : Equiv.Perm ↥S, v.permAct (Equiv.Perm.ofSubtype σ)

theorem DataVec.smooth_add {D : Type*} [DecidableEq D] {k d : ℕ}
    (S : Finset D) (v w : DataVec D k d) :
    DataVec.smooth S (v + w) = DataVec.smooth S v + DataVec.smooth S w := by
  simp only [DataVec.smooth, DataVec.permAct_add, Finset.sum_add_distrib]

theorem DataVec.smooth_smul {D : Type*} [DecidableEq D] {k d : ℕ}
    (S : Finset D) (c : ℤ) (v : DataVec D k d) :
    DataVec.smooth S (c • v) = c • DataVec.smooth S v := by
  simp only [DataVec.smooth, DataVec.permAct_smul, Finset.smul_sum]

private theorem finsupp_sum_apply {α β ι : Type*} [AddCommMonoid β]
    (s : Finset ι) (f : ι → α →₀ β) (x : α) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

private theorem dataVec_zsmul_apply {D : Type*} {k d : ℕ}
    (c : ℤ) (v : DataVec D k d) (x : KSet D k) :
    (c • v) x = c • v x := rfl

theorem DataVec.smooth_apply_eq_zero_of_not_subset {D : Type*} [DecidableEq D] {k d : ℕ}
    {S : Finset D} {v : DataVec D k d} (hv : v.supportVerts ⊆ S)
    {x : KSet D k} (hx : ¬ x.1 ⊆ S) :
    DataVec.smooth S v x = 0 := by
  simp only [DataVec.smooth, finsupp_sum_apply, DataVec.permAct_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  by_contra hne
  apply hx
  intro α hα
  have hα_img : Equiv.Perm.ofSubtype σ α ∈ (permKSet (Equiv.Perm.ofSubtype σ) x).1 :=
    Finset.mem_map_of_mem _ hα
  have hmemS : Equiv.Perm.ofSubtype σ α ∈ S :=
    hv (DataVec.mem_supportVerts_iff.mpr ⟨permKSet (Equiv.Perm.ofSubtype σ) x, hα_img, hne⟩)
  by_contra hαnotS
  rw [Equiv.Perm.ofSubtype_apply_of_not_mem σ hαnotS] at hmemS
  exact hαnotS hmemS

/-- Helper: `Equiv.Perm ↥S` acts transitively on `k`-element subsets of `S`. -/
private theorem exists_perm_ofSubtype_maps_kset {D : Type*} [DecidableEq D] {k : ℕ}
    {S : Finset D} {x z : KSet D k} (hxS : x.1 ⊆ S) (hzS : z.1 ⊆ S) :
    ∃ σ : Equiv.Perm ↥S, permKSet (Equiv.Perm.ofSubtype σ) x = z := by
  have hcard1 : x.1.card = z.1.card := by rw [x.2, z.2]
  have hcard2 : (S \ x.1).card = (S \ z.1).card := by
    rw [Finset.card_sdiff_of_subset hxS, Finset.card_sdiff_of_subset hzS, hcard1]
  let e1 : ↥x.1 ≃ ↥z.1 := Fintype.equivOfCardEq (by simp [hcard1])
  let e2 : ↥(S \ x.1) ≃ ↥(S \ z.1) := Fintype.equivOfCardEq (by simp [hcard2])
  let σ : Equiv.Perm ↥S :=
    { toFun := fun a =>
        if ha : a.1 ∈ x.1 then ⟨(e1 ⟨a.1, ha⟩).1, hzS (e1 ⟨a.1, ha⟩).2⟩
        else ⟨(e2 ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, ha⟩⟩).1,
          (Finset.mem_sdiff.mp (e2 ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, ha⟩⟩).2).1⟩
      invFun := fun b =>
        if hb : b.1 ∈ z.1 then ⟨(e1.symm ⟨b.1, hb⟩).1, hxS (e1.symm ⟨b.1, hb⟩).2⟩
        else ⟨(e2.symm ⟨b.1, Finset.mem_sdiff.mpr ⟨b.2, hb⟩⟩).1,
          (Finset.mem_sdiff.mp (e2.symm ⟨b.1, Finset.mem_sdiff.mpr ⟨b.2, hb⟩⟩).2).1⟩
      left_inv := fun a => by
        by_cases ha : a.1 ∈ x.1
        · simp [ha]
        · have hnot : (e2 ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, ha⟩⟩).1 ∉ z.1 :=
            (Finset.mem_sdiff.mp (e2 ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, ha⟩⟩).2).2
          simp [ha, hnot]
      right_inv := fun b => by
        by_cases hb : b.1 ∈ z.1
        · simp [hb]
        · have hnot : (e2.symm ⟨b.1, Finset.mem_sdiff.mpr ⟨b.2, hb⟩⟩).1 ∉ x.1 :=
            (Finset.mem_sdiff.mp (e2.symm ⟨b.1, Finset.mem_sdiff.mpr ⟨b.2, hb⟩⟩).2).2
          simp [hb, hnot] }
  refine ⟨σ, Subtype.ext ?_⟩
  ext b
  rw [permKSet_val]
  simp only [Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [Equiv.Perm.ofSubtype_apply_of_mem σ (hxS ha)]
    simp [σ, ha]
  · intro hb
    refine ⟨(e1.symm ⟨b, hb⟩).1, (e1.symm ⟨b, hb⟩).2, ?_⟩
    rw [Equiv.Perm.ofSubtype_apply_of_mem σ (hxS (e1.symm ⟨b, hb⟩).2)]
    simp [σ, (e1.symm ⟨b, hb⟩).2]

/-- **Lemma 11.9 (`lem:smoothing`)**: There exists a positive constant `c` (depending only on `k`
and `S`) such that for every `v` supported in `S` and every `x ∈ [S]^k`,
`(smooth S v) x = c • 𝔓(v)`. -/
theorem lem_smoothing {D : Type*} [DecidableEq D] {k d : ℕ} (S : Finset D) :
    ∃ c : ℕ, 0 < c ∧
      ∀ (v : DataVec D k d), v.supportVerts ⊆ S →
        ∀ x : KSet D k, x.1 ⊆ S →
          DataVec.smooth S v x = (c : ℤ) • DataVec.dataProj v := by
  by_cases hex : ∃ x₀ : KSet D k, x₀.1 ⊆ S
  · obtain ⟨x₀, hx₀S⟩ := hex
    have hperm_one : ∀ y : KSet D k,
        permKSet (Equiv.Perm.ofSubtype (1 : Equiv.Perm ↥S)) y = y := by
      intro y
      rw [map_one]
      apply Subtype.ext
      rw [permKSet_val]
      ext a
      simp [show (1 : Equiv.Perm D).symm = 1 from inv_one]
    let c : ℕ :=
      (Finset.univ.filter (fun σ : Equiv.Perm ↥S =>
        permKSet (Equiv.Perm.ofSubtype σ) x₀ = x₀)).card
    have hc_pos : 0 < c := Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hperm_one x₀⟩⟩
    have hfiber : ∀ x z : KSet D k, x.1 ⊆ S → z.1 ⊆ S →
        (Finset.univ.filter (fun σ : Equiv.Perm ↥S =>
          permKSet (Equiv.Perm.ofSubtype σ) x = z)).card = c := by
      intro x z hxS hzS
      obtain ⟨τ₁, hτ₁⟩ := exists_perm_ofSubtype_maps_kset hx₀S hxS
      obtain ⟨τ₂, hτ₂⟩ := exists_perm_ofSubtype_maps_kset hx₀S hzS
      have hmul : ∀ (σ₁ σ₂ : Equiv.Perm ↥S) (y : KSet D k),
          permKSet (Equiv.Perm.ofSubtype (σ₁ * σ₂)) y =
            permKSet (Equiv.Perm.ofSubtype σ₁) (permKSet (Equiv.Perm.ofSubtype σ₂) y) := by
        intro σ₁ σ₂ y
        apply Subtype.ext
        change y.1.map (Equiv.Perm.ofSubtype (σ₁ * σ₂)).toEmbedding =
          (y.1.map (Equiv.Perm.ofSubtype σ₂).toEmbedding).map (Equiv.Perm.ofSubtype σ₁).toEmbedding
        rw [Finset.map_map, map_mul]; rfl
      refine Finset.card_bij (fun σ _ => τ₂⁻¹ * σ * τ₁) ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        rw [hmul, hmul, hτ₁, hσ, ← hτ₂, ← hmul, inv_mul_cancel]
        exact hperm_one x₀
      · intro σ₁ _ σ₂ _ h
        have h1 := mul_right_cancel h
        exact mul_left_cancel h1
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        refine ⟨τ₂ * σ * τ₁⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by group⟩
        have hτ₁_inv : permKSet (Equiv.Perm.ofSubtype τ₁⁻¹) x = x₀ := by
          rw [← hτ₁, ← hmul, inv_mul_cancel]
          exact hperm_one x₀
        rw [hmul, hmul, hτ₁_inv, hσ, hτ₂]
    refine ⟨c, hc_pos, fun v hvS x hxS => ?_⟩
    simp only [DataVec.smooth, finsupp_sum_apply, DataVec.permAct_apply,
      DataVec.dataProj_apply, Finsupp.sum]
    have hsupp_sub : ∀ z ∈ v.support, z.1 ⊆ S := fun z hz α hα =>
      hvS (DataVec.mem_supportVerts_iff.mpr ⟨z, hα, Finsupp.mem_support_iff.mp hz⟩)
    have hgroup : ∑ σ : Equiv.Perm ↥S, v (permKSet (Equiv.Perm.ofSubtype σ) x) =
        ∑ z ∈ v.support,
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ↥S =>
            permKSet (Equiv.Perm.ofSubtype σ) x = z), v z := by
      have h1 := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (Equiv.Perm ↥S)))
        (t := v.support ∪ Finset.univ.image (fun σ : Equiv.Perm ↥S =>
          permKSet (Equiv.Perm.ofSubtype σ) x))
        (g := fun σ => permKSet (Equiv.Perm.ofSubtype σ) x)
        (f := fun σ => v (permKSet (Equiv.Perm.ofSubtype σ) x))
        (fun σ _ => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ σ)))
      rw [← h1]
      symm
      refine Finset.sum_subset_zero_on_sdiff Finset.subset_union_left ?_ ?_
      · intro z hz
        have hznot : z ∉ v.support := (Finset.mem_sdiff.mp hz).2
        have hvz0 : v z = 0 := Finsupp.notMem_support_iff.mp hznot
        refine Finset.sum_eq_zero fun σ hσ => ?_
        rw [(Finset.mem_filter.mp hσ).2, hvz0]
      · intro z _
        refine Finset.sum_congr rfl fun σ hσ => ?_
        rw [(Finset.mem_filter.mp hσ).2]
    rw [hgroup, Finset.smul_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [Finset.sum_const, hfiber x z hxS (hsupp_sub z hz)]
    ext i; simp
  · push Not at hex
    exact ⟨1, Nat.one_pos, fun _ _ x hxS => absurd hxS (hex x)⟩

/-- **Lemma 11.10 (`lem:reversibility-characterisation`)**: For a finite set `I` of data vectors
and `y ∈ I`, `y` is reversible in `Perm(I)` if and only if `𝔓(y)` is reversible in `𝔓(I)`. -/
theorem lem_reversibility_characterisation {D : Type*} {k d : ℕ}
    (I : Finset (DataVec D k d)) {y : DataVec D k d} (hy : y ∈ I) :
    DataVec.IsReversible (I : Set (DataVec D k d)) y ↔
      IsReversible (DataVec.dataProj '' (I : Set (DataVec D k d))) (DataVec.dataProj y) := by
  classical
  constructor
  · rintro ⟨_, hneg⟩
    have hmap := map_mem_nSums (DataVec.dataProj (D := D) (k := k) (d := d)) hneg
    rw [map_neg] at hmap
    have himg : DataVec.dataProj '' DataVec.permClosure (I : Set (DataVec D k d)) =
        DataVec.dataProj '' (I : Set (DataVec D k d)) := by
      ext u
      simp only [Set.mem_image, DataVec.mem_permClosure_iff]
      constructor
      · rintro ⟨_, ⟨v, hvI, π, rfl⟩, rfl⟩
        exact ⟨v, hvI, (DataVec.dataProj_permAct π v).symm⟩
      · rintro ⟨v, hvI, rfl⟩
        exact ⟨v, ⟨v, hvI, 1, (DataVec.permAct_one v).symm⟩, rfl⟩
    rwa [himg] at hmap
  · intro hneg
    refine ⟨hy, ?_⟩
    let S : Finset D := I.biUnion DataVec.supportVerts
    have hI_supp : ∀ v ∈ I, v.supportVerts ⊆ S := fun v hv =>
      Finset.subset_biUnion_of_mem DataVec.supportVerts hv
    obtain ⟨c, _, hsmooth⟩ := lem_smoothing (D := D) (k := k) (d := d) S
    have hex_comb : ∀ u ∈ nSums (DataVec.dataProj '' (I : Set (DataVec D k d))),
        ∃ a : DataVec D k d → ℕ, ∑ v ∈ I, (a v : ℤ) • DataVec.dataProj v = u := by
      intro u hu
      induction hu using AddSubmonoid.closure_induction with
      | mem w hw =>
        rcases hw with ⟨v₀, hv₀I, rfl⟩
        have hv₀I' : v₀ ∈ I := Finset.mem_coe.mp hv₀I
        refine ⟨fun v => if v = v₀ then 1 else 0, ?_⟩
        simp [hv₀I']
      | zero => exact ⟨0, by simp⟩
      | add u₁ u₂ _ _ ih₁ ih₂ =>
        obtain ⟨a₁, ha₁⟩ := ih₁
        obtain ⟨a₂, ha₂⟩ := ih₂
        refine ⟨fun v => a₁ v + a₂ v, ?_⟩
        simp only [Nat.cast_add, add_smul, Finset.sum_add_distrib, ha₁, ha₂]
    obtain ⟨a, ha⟩ := hex_comb (-DataVec.dataProj y) hneg
    have hsum_smooth : ∑ v ∈ I, (a v : ℤ) • DataVec.smooth S v = -DataVec.smooth S y := by
      ext x i
      rw [finsupp_sum_apply]
      simp only [dataVec_zsmul_apply, Finsupp.coe_neg, Pi.neg_apply, Finset.sum_apply]
      by_cases hxS : x.1 ⊆ S
      · have hv_sm : ∀ v ∈ I, DataVec.smooth S v x = (c : ℤ) • DataVec.dataProj v := fun v hv =>
          hsmooth v (hI_supp v hv) x hxS
        have hy_sm : DataVec.smooth S y x = (c : ℤ) • DataVec.dataProj y :=
          hsmooth y (hI_supp y hy) x hxS
        have hsum_vec : ∑ v ∈ I, (a v : ℤ) • DataVec.smooth S v x =
            (c : ℤ) • (-DataVec.dataProj y) := by
          rw [← ha, Finset.smul_sum]
          refine Finset.sum_congr rfl fun v hv => ?_
          rw [hv_sm v hv, smul_comm]
        have hi := congrFun hsum_vec i
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hi
        rw [show (∑ v ∈ I, ((a v : ℤ) • DataVec.smooth S v x) i) =
            (c : ℤ) * -DataVec.dataProj y i by simpa [smul_eq_mul] using hi]
        rw [hy_sm]
        simp
      · have h0v : ∀ v ∈ I, DataVec.smooth S v x = 0 := fun v hv =>
          DataVec.smooth_apply_eq_zero_of_not_subset (hI_supp v hv) hxS
        have h0y : DataVec.smooth S y x = 0 :=
          DataVec.smooth_apply_eq_zero_of_not_subset (hI_supp y hy) hxS
        have hsum0 : ∑ v ∈ I, ((a v : ℤ) • DataVec.smooth S v x) i = 0 :=
          Finset.sum_eq_zero fun v hv => by simp [h0v v hv]
        rw [hsum0, h0y]
        simp
    have hneg_y : -y =
        (∑ v ∈ I, a v • DataVec.smooth S v) +
        ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm ↥S), y.permAct (Equiv.Perm.ofSubtype σ) := by
      have h1 : DataVec.smooth S y =
          y + ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm ↥S), y.permAct (Equiv.Perm.ofSubtype σ) := by
        rw [DataVec.smooth, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm ↥S))]
        simp [map_one, DataVec.permAct_one]
      have h2 : ∑ v ∈ I, a v • DataVec.smooth S v = ∑ v ∈ I, (a v : ℤ) • DataVec.smooth S v := by
        refine Finset.sum_congr rfl fun v _ => ?_
        ext x i; simp
      rw [h2, hsum_smooth, h1]
      abel
    rw [hneg_y]
    refine add_mem_nSums ?_ ?_
    · refine sum_mem_nSums fun v hv => nsmul_mem_nSums ?_ (a v)
      exact sum_mem_nSums fun σ _ =>
        mem_nSums_of_mem ⟨v, hv, Equiv.Perm.ofSubtype σ, rfl⟩
    · exact sum_mem_nSums fun σ _ =>
        mem_nSums_of_mem ⟨y, hy, Equiv.Perm.ofSubtype σ, rfl⟩

/-- **Lemma 11.12 (`lem:boundeddatasolutions`)**: Let `I₁, I₂` partition a finite set `I` of data
vectors into reversible and nonreversible elements in `Perm(I)`. For any finite nonnegative
integer decomposition `v = ∑ y ∈ S₁, a y • y + ∑ w ∈ S₂, b w • w` with `S₁ ⊆ Perm(I₁)` and
`S₂ ⊆ Perm(I₂)`,
`∑ w ∈ S₂, b w ≤ |𝔓(I₂)| · (‖𝔓(I)‖_{1,∞} + ‖𝔓(v)‖_∞ + 2)^(d + |I|)`. -/
theorem lem_bounded_data_solutions {D : Type*} [DecidableEq D] {k d : ℕ}
    (I I₁ I₂ : Finset (DataVec D k d))
    (hpart : I = I₁ ∪ I₂)
    (_hI₁ : ∀ y ∈ I₁, DataVec.IsReversible (I : Set (DataVec D k d)) y)
    (hI₂ : ∀ w ∈ I₂, ¬ DataVec.IsReversible (I : Set (DataVec D k d)) w)
    (v : DataVec D k d)
    (S₁ S₂ : Finset (DataVec D k d))
    (hS₁ : ∀ y ∈ S₁, y ∈ DataVec.permClosure (I₁ : Set (DataVec D k d)))
    (hS₂ : ∀ w ∈ S₂, w ∈ DataVec.permClosure (I₂ : Set (DataVec D k d)))
    (a b : DataVec D k d → ℕ)
    (hv : v = (∑ y ∈ S₁, a y • y) + (∑ w ∈ S₂, b w • w)) :
    ∑ w ∈ S₂, b w ≤
      (I₂.image DataVec.dataProj).card *
        (familyL1InfNorm (I.image DataVec.dataProj) + infNorm (DataVec.dataProj v) + 2) ^
          (d + I.card) := by
  let U₁ : Finset (Fin d → ℤ) := I₁.image DataVec.dataProj
  let U₂ : Finset (Fin d → ℤ) := I₂.image DataVec.dataProj
  have hU_eq : U₁ ∪ U₂ = I.image DataVec.dataProj := by
    rw [hpart, Finset.image_union]
  have hnonrev_U₂ : ∀ u ∈ U₂,
      ¬ IsReversible ((U₁ ∪ U₂ : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) u := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨w, hwI₂, rfl⟩
    intro hrev
    have hwI : w ∈ I := hpart ▸ Finset.mem_union_right I₁ hwI₂
    have hset : ((U₁ ∪ U₂ : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) =
        DataVec.dataProj '' (I : Set (DataVec D k d)) := by
      rw [hU_eq]; simp
    rw [hset] at hrev
    exact hI₂ w hwI₂ ((lem_reversibility_characterisation I hwI).mpr hrev)
  let A' : (Fin d → ℤ) → ℕ := fun u => ∑ y ∈ S₁.filter (fun y => DataVec.dataProj y = u), a y
  let B' : (Fin d → ℤ) → ℕ := fun u => ∑ w ∈ S₂.filter (fun w => DataVec.dataProj w = u), b w
  have hS₁_proj : ∀ y ∈ S₁, DataVec.dataProj y ∈ U₁ := fun y hy => by
    rcases hS₁ y hy with ⟨y₀, hy₀, π, rfl⟩
    rw [DataVec.dataProj_permAct]
    exact Finset.mem_image_of_mem _ hy₀
  have hS₂_proj : ∀ w ∈ S₂, DataVec.dataProj w ∈ U₂ := fun w hw => by
    rcases hS₂ w hw with ⟨w₀, hw₀, π, rfl⟩
    rw [DataVec.dataProj_permAct]
    exact Finset.mem_image_of_mem _ hw₀
  have hproj_v : DataVec.dataProj v =
      (∑ u ∈ U₁, (A' u : ℤ) • u) + (∑ u ∈ U₂, (B' u : ℤ) • u) := by
    rw [hv, map_add, map_sum, map_sum]
    congr 1
    · rw [← Finset.sum_fiberwise_of_maps_to (t := U₁) (g := DataVec.dataProj) hS₁_proj]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [A', Nat.cast_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [map_nsmul, (Finset.mem_filter.mp hy).2]
      ext i; simp
    · rw [← Finset.sum_fiberwise_of_maps_to (t := U₂) (g := DataVec.dataProj) hS₂_proj]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [B', Nat.cast_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [map_nsmul, (Finset.mem_filter.mp hw).2]
      ext i; simp
  have hsum_B' : ∑ w ∈ S₂, b w = ∑ u ∈ U₂, B' u :=
    (Finset.sum_fiberwise_of_maps_to (t := U₂) (g := DataVec.dataProj) (f := b) hS₂_proj).symm
  rw [hsum_B']
  have hbound := lem_bound_non_rev U₁ U₂ hnonrev_U₂ (DataVec.dataProj v) A' B' hproj_v
  rw [hU_eq] at hbound
  refine hbound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ?_))
  have hcard_le : (I.image DataVec.dataProj).card ≤ I.card := Finset.card_image_le
  omega

/-- For the reversible part `I₁` of `I`, every element of `Perm(I₁)` is reversible inside
`Perm(I₁)` itself, hence `ℕ-Sums(Perm(I₁)) = ℤ-Sums(Perm(I₁))`. -/
theorem nSums_permClosure_reversible_eq_zSums {D : Type*} [DecidableEq D] {k d : ℕ}
    (I I₁ I₂ : Finset (DataVec D k d))
    (hpart : I = I₁ ∪ I₂)
    (hI₁ : ∀ y ∈ I₁, DataVec.IsReversible (I : Set (DataVec D k d)) y)
    (hI₂ : ∀ w ∈ I₂, ¬ DataVec.IsReversible (I : Set (DataVec D k d)) w) :
    nSums (DataVec.permClosure (I₁ : Set (DataVec D k d))) =
      zSums (DataVec.permClosure (I₁ : Set (DataVec D k d))) := by
  apply Set.Subset.antisymm (nSums_subset_zSums _)
  intro x hx
  have hneg_gen : ∀ g ∈ DataVec.permClosure (I₁ : Set (DataVec D k d)),
      -g ∈ nSums (DataVec.permClosure (I₁ : Set (DataVec D k d))) := by
    rintro g ⟨y, hyI₁, π, rfl⟩
    have hyrev := hI₁ y hyI₁
    have hsplit : ∀ u ∈ nSums (DataVec.permClosure (I : Set (DataVec D k d))),
        ∃ u₁ ∈ nSums (DataVec.permClosure (I₁ : Set (DataVec D k d))),
        ∃ u₂ ∈ nSums (DataVec.permClosure (I₂ : Set (DataVec D k d))),
          u = u₁ + u₂ ∧
          (u₂ ≠ 0 → ∃ w ∈ I₂, ∃ r ∈ nSums (DataVec.permClosure (I : Set (DataVec D k d))),
            u₂ = w.permAct 1 + r ∨ ∃ π' : Equiv.Perm D, u₂ = w.permAct π' + r) := by
      intro u hu
      induction hu using AddSubmonoid.closure_induction with
      | mem z hz =>
        rcases hz with ⟨z₀, hz₀I, σ, rfl⟩
        rw [hpart] at hz₀I
        rcases Finset.mem_union.mp hz₀I with h1 | h2
        · exact ⟨z₀.permAct σ, mem_nSums_of_mem ⟨z₀, h1, σ, rfl⟩, 0, zero_mem_nSums _,
            by simp, fun h => absurd rfl h⟩
        · exact ⟨0, zero_mem_nSums _, z₀.permAct σ, mem_nSums_of_mem ⟨z₀, h2, σ, rfl⟩,
            by simp, fun _ => ⟨z₀, h2, 0, zero_mem_nSums _, Or.inr ⟨σ, by simp⟩⟩⟩
      | zero =>
        exact ⟨0, zero_mem_nSums _, 0, zero_mem_nSums _, by simp, fun h => absurd rfl h⟩
      | add a b _ _ iha ihb =>
        obtain ⟨a₁, ha₁, a₂, ha₂, rfl, ha₂_ex⟩ := iha
        obtain ⟨b₁, hb₁, b₂, hb₂, rfl, hb₂_ex⟩ := ihb
        refine ⟨a₁ + b₁, add_mem_nSums ha₁ hb₁, a₂ + b₂, add_mem_nSums ha₂ hb₂, by abel, ?_⟩
        intro hab
        by_cases ha0 : a₂ = 0
        · have hb0 : b₂ ≠ 0 := by intro h; apply hab; simp [ha0, h]
          obtain ⟨w, hw, r, hr, hcase⟩ := hb₂_ex hb0
          refine ⟨w, hw, r, hr, ?_⟩
          rcases hcase with h | ⟨σ, h⟩
          · exact Or.inl (by simp [ha0, h])
          · exact Or.inr ⟨σ, by simp [ha0, h]⟩
        · obtain ⟨w, hw, r, hr, hcase⟩ := ha₂_ex ha0
          have hb₂I : b₂ ∈ nSums (DataVec.permClosure (I : Set (DataVec D k d))) :=
            nSums_mono (fun z hz => by
              rcases hz with ⟨z₀, hz₀, σ, h⟩
              exact ⟨z₀, hpart ▸ Finset.mem_union_right I₁ hz₀, σ, h⟩) hb₂
          refine ⟨w, hw, r + b₂, add_mem_nSums hr hb₂I, ?_⟩
          rcases hcase with h | ⟨σ, h⟩
          · exact Or.inl (by rw [h]; abel)
          · exact Or.inr ⟨σ, by rw [h]; abel⟩
    obtain ⟨u₁, hu₁, u₂, hu₂, hny, hu₂_ex⟩ := hsplit (-y) hyrev.2
    have hu₂0 : u₂ = 0 := by
      by_contra hne
      obtain ⟨w, hwI₂, r, hr, hcase⟩ := hu₂_ex hne
      have hw_proj : -DataVec.dataProj w ∈
          nSums (DataVec.dataProj '' (I : Set (DataVec D k d))) := by
        have hproj0 : DataVec.dataProj y + DataVec.dataProj u₁ + DataVec.dataProj u₂ = 0 := by
          have : y + (u₁ + u₂) = 0 := by rw [← hny]; abel
          have := congrArg DataVec.dataProj this
          simpa [map_add, map_zero, add_assoc] using this
        have hproj_u₂ : DataVec.dataProj u₂ = DataVec.dataProj w + DataVec.dataProj r := by
          rcases hcase with h | ⟨σ, h⟩
          · rw [h, map_add, DataVec.dataProj_permAct]
          · rw [h, map_add, DataVec.dataProj_permAct]
        have hneg_w : -DataVec.dataProj w =
            DataVec.dataProj y + DataVec.dataProj u₁ + DataVec.dataProj r := by
          rw [hproj_u₂] at hproj0
          funext i
          have hi := congrFun hproj0 i
          simp only [Pi.add_apply, Pi.zero_apply, Pi.neg_apply] at hi ⊢
          linarith
        rw [hneg_w]
        have himg : DataVec.dataProj '' DataVec.permClosure (I : Set (DataVec D k d)) =
            DataVec.dataProj '' (I : Set (DataVec D k d)) := by
          ext v; simp only [Set.mem_image, DataVec.mem_permClosure_iff]
          constructor
          · rintro ⟨_, ⟨z, hz, σ, rfl⟩, rfl⟩
            exact ⟨z, hz, (DataVec.dataProj_permAct σ z).symm⟩
          · rintro ⟨z, hz, rfl⟩
            exact ⟨z, ⟨z, hz, 1, (DataVec.permAct_one z).symm⟩, rfl⟩
        have hu₁I : u₁ ∈ nSums (DataVec.permClosure (I : Set (DataVec D k d))) :=
          nSums_mono (fun z hz => by
            rcases hz with ⟨z₀, hz₀, σ, h⟩
            exact ⟨z₀, hpart ▸ Finset.mem_union_left I₂ hz₀, σ, h⟩) hu₁
        have h1 : DataVec.dataProj y ∈ nSums (DataVec.dataProj '' (I : Set (DataVec D k d))) :=
          mem_nSums_of_mem ⟨y, hpart ▸ Finset.mem_union_left I₂ hyI₁, rfl⟩
        have h2 : DataVec.dataProj u₁ ∈ nSums (DataVec.dataProj '' (I : Set (DataVec D k d))) := by
          simpa [himg] using map_mem_nSums DataVec.dataProj hu₁I
        have h3 : DataVec.dataProj r ∈ nSums (DataVec.dataProj '' (I : Set (DataVec D k d))) := by
          simpa [himg] using map_mem_nSums DataVec.dataProj hr
        exact add_mem_nSums (add_mem_nSums h1 h2) h3
      have hwI : w ∈ I := hpart ▸ Finset.mem_union_right I₁ hwI₂
      exact hI₂ w hwI₂ ((lem_reversibility_characterisation I hwI).mpr hw_proj)
    rw [hu₂0, add_zero] at hny
    let hperm_hom : DataVec D k d →+ DataVec D k d :=
      { toFun := fun v => v.permAct π
        map_zero' := by ext a i; simp [DataVec.permAct_apply]
        map_add' := DataVec.permAct_add π }
    have hmap := map_mem_nSums hperm_hom (hny ▸ hu₁)
    have hneg_act : hperm_hom (-y) = -(y.permAct π) := DataVec.permAct_neg π y
    rw [hneg_act] at hmap
    refine nSums_mono ?_ hmap
    rintro _ ⟨_, ⟨z, hzI₁, σ, rfl⟩, rfl⟩
    exact ⟨z, hzI₁, σ * π, (DataVec.permAct_mul σ π z).symm⟩
  suffices hboth : x ∈ nSums (DataVec.permClosure (I₁ : Set (DataVec D k d))) ∧
      -x ∈ nSums (DataVec.permClosure (I₁ : Set (DataVec D k d))) from hboth.1
  induction hx using AddSubgroup.closure_induction with
  | mem g hg => exact ⟨mem_nSums_of_mem hg, hneg_gen g hg⟩
  | zero => exact ⟨zero_mem_nSums _, by simpa using zero_mem_nSums _⟩
  | add a b _ _ iha ihb =>
    exact ⟨add_mem_nSums iha.1 ihb.1, by rw [neg_add]; exact add_mem_nSums iha.2 ihb.2⟩
  | neg a _ iha => exact ⟨iha.2, by rw [neg_neg]; exact iha.1⟩

/-- **Theorem 11.13 (`thm:prob2aux`)**: Let `I₁, I₂` partition a finite set `I` of data vectors
into reversible and nonreversible elements in `Perm(I)`. Let
`s_max = max_{w ∈ I₂} |supp(w)|`, and let `S̃ ⊆ D` satisfy `supp(v) ⊆ S̃` and
`|S̃| ≥ |supp(v)| + s_max · |𝔓(I₂)| · (‖𝔓(I)‖_{1,∞} + ‖𝔓(v)‖_∞ + 2)^(d + |I|)`.
Let `Ĩ₂ = {w ∈ Perm(I₂) | supp(w) ⊆ S̃}`. Then
`v ∈ ℕ-Sums(Perm(I))` if and only if there exist `u₁ ∈ ℕ-Sums(Perm(I₁))` and `u₂ ∈ ℕ-Sums(Ĩ₂)`
with `v = u₁ + u₂`. -/
theorem thm_prob2aux {D : Type*} [DecidableEq D] {k d : ℕ}
    (I I₁ I₂ : Finset (DataVec D k d))
    (hpart : I = I₁ ∪ I₂)
    (hI₁ : ∀ y ∈ I₁, DataVec.IsReversible (I : Set (DataVec D k d)) y)
    (hI₂ : ∀ w ∈ I₂, ¬ DataVec.IsReversible (I : Set (DataVec D k d)) w)
    (v : DataVec D k d) (Sbar : Finset D) (hvSbar : v.supportVerts ⊆ Sbar)
    (hSbar_card :
      v.supportVerts.card +
        (I₂.sup (fun w => w.supportVerts.card)) *
          ((I₂.image DataVec.dataProj).card *
            (familyL1InfNorm (I.image DataVec.dataProj) + infNorm (DataVec.dataProj v) + 2) ^
              (d + I.card)) ≤ Sbar.card) :
    let I₂tilde : Set (DataVec D k d) :=
      {w ∈ DataVec.permClosure (I₂ : Set (DataVec D k d)) | w.supportVerts ⊆ Sbar}
    v ∈ nSums (DataVec.permClosure (I : Set (DataVec D k d))) ↔
      ∃ u₁ ∈ nSums (DataVec.permClosure (I₁ : Set (DataVec D k d))),
      ∃ u₂ ∈ nSums I₂tilde, v = u₁ + u₂ := by
  intro I₂tilde
  constructor
  · intro hv
    have hfin_split : ∀ u ∈ nSums (DataVec.permClosure (I : Set (DataVec D k d))),
        ∃ (S₁ S₂ : Finset (DataVec D k d)) (a b : DataVec D k d → ℕ),
          (∀ y ∈ S₁, y ∈ DataVec.permClosure (I₁ : Set (DataVec D k d))) ∧
          (∀ w ∈ S₂, w ∈ DataVec.permClosure (I₂ : Set (DataVec D k d))) ∧
          (∀ w ∈ S₂, 0 < b w) ∧
          u = (∑ y ∈ S₁, a y • y) + (∑ w ∈ S₂, b w • w) := by
      intro u hu
      induction hu using AddSubmonoid.closure_induction with
      | mem z hz =>
        rcases hz with ⟨z₀, hz₀I, π, rfl⟩
        rw [hpart] at hz₀I
        rcases Finset.mem_union.mp hz₀I with h1 | h2
        · exact ⟨{z₀.permAct π}, ∅, fun _ => 1, fun _ => 0,
            by simp only [Finset.mem_singleton, forall_eq]; exact ⟨z₀, h1, π, rfl⟩,
            by simp, by simp, by simp⟩
        · exact ⟨∅, {z₀.permAct π}, fun _ => 0, fun _ => 1,
            by simp,
            by simp only [Finset.mem_singleton, forall_eq]; exact ⟨z₀, h2, π, rfl⟩,
            by simp, by simp⟩
      | zero => exact ⟨∅, ∅, 0, 0, by simp, by simp, by simp, by simp⟩
      | add x₁ x₂ _ _ ih₁ ih₂ =>
        obtain ⟨S₁, S₂, a, b, hS₁, hS₂, hbpos, rfl⟩ := ih₁
        obtain ⟨T₁, T₂, a', b', hT₁, hT₂, hb'pos, rfl⟩ := ih₂
        refine ⟨S₁ ∪ T₁, S₂ ∪ T₂,
          fun y => (if y ∈ S₁ then a y else 0) + (if y ∈ T₁ then a' y else 0),
          fun w => (if w ∈ S₂ then b w else 0) + (if w ∈ T₂ then b' w else 0),
          fun y hy => (Finset.mem_union.mp hy).elim (hS₁ y) (hT₁ y),
          fun w hw => (Finset.mem_union.mp hw).elim (hS₂ w) (hT₂ w),
          fun w hw => by
            rcases Finset.mem_union.mp hw with h | h
            · have := hbpos w h; simp [h]; omega
            · have := hb'pos w h; simp [h]; omega, ?_⟩
        have hsum1 :
            ∑ y ∈ S₁ ∪ T₁, ((if y ∈ S₁ then a y else 0) + (if y ∈ T₁ then a' y else 0)) • y =
              (∑ y ∈ S₁, a y • y) + (∑ y ∈ T₁, a' y • y) := by
          simp only [add_smul, Finset.sum_add_distrib]
          congr 1
          · rw [← Finset.sum_subset Finset.subset_union_left (fun y _ hy => by simp [hy])]
            exact Finset.sum_congr rfl fun y hy => by simp [hy]
          · rw [← Finset.sum_subset Finset.subset_union_right (fun y _ hy => by simp [hy])]
            exact Finset.sum_congr rfl fun y hy => by simp [hy]
        have hsum2 :
            ∑ w ∈ S₂ ∪ T₂, ((if w ∈ S₂ then b w else 0) + (if w ∈ T₂ then b' w else 0)) • w =
              (∑ w ∈ S₂, b w • w) + (∑ w ∈ T₂, b' w • w) := by
          simp only [add_smul, Finset.sum_add_distrib]
          congr 1
          · rw [← Finset.sum_subset Finset.subset_union_left (fun w _ hw => by simp [hw])]
            exact Finset.sum_congr rfl fun w hw => by simp [hw]
          · rw [← Finset.sum_subset Finset.subset_union_right (fun w _ hw => by simp [hw])]
            exact Finset.sum_congr rfl fun w hw => by simp [hw]
        rw [hsum1, hsum2]; abel
    obtain ⟨S₁, S₂, a, b, hS₁, hS₂, hbpos, hv_eq⟩ := hfin_split v hv
    have hbound := lem_bounded_data_solutions I I₁ I₂ hpart hI₁ hI₂ v S₁ S₂ hS₁ hS₂ a b hv_eq
    let Shat : Finset D := S₂.biUnion DataVec.supportVerts
    have hS₂_card_le : S₂.card ≤ ∑ w ∈ S₂, b w := by
      calc S₂.card = ∑ _w ∈ S₂, 1 := by simp
        _ ≤ ∑ w ∈ S₂, b w := Finset.sum_le_sum fun w hw => hbpos w hw
    have hShat_card : Shat.card ≤ (I₂.sup (fun w => w.supportVerts.card)) * S₂.card := by
      calc Shat.card ≤ ∑ w ∈ S₂, w.supportVerts.card := Finset.card_biUnion_le
        _ ≤ ∑ _w ∈ S₂, I₂.sup (fun w => w.supportVerts.card) := by
            refine Finset.sum_le_sum fun w hw => ?_
            rcases hS₂ w hw with ⟨w₀, hw₀, π, rfl⟩
            have hcard_eq : (w₀.permAct π).supportVerts.card = w₀.supportVerts.card := by
              have hset : (w₀.permAct π).supportVerts =
                  w₀.supportVerts.map π.symm.toEmbedding := by
                ext α
                simp only [DataVec.mem_supportVerts_iff, Finset.mem_map, Equiv.toEmbedding_apply,
                  DataVec.permAct_apply]
                constructor
                · rintro ⟨x, hαx, hxne⟩
                  exact ⟨π α, ⟨permKSet π x, Finset.mem_map_of_mem _ hαx, hxne⟩, by simp⟩
                · rintro ⟨β, ⟨x, hβx, hxne⟩, rfl⟩
                  refine ⟨permKSet π.symm x, Finset.mem_map_of_mem _ hβx, ?_⟩
                  have hcomp : permKSet π (permKSet π.symm x) = x := Subtype.ext (by
                    change (x.1.map π.symm.toEmbedding).map π.toEmbedding = x.1
                    ext t; simp)
                  rwa [hcomp]
              rw [hset, Finset.card_map]
            rw [hcard_eq]
            exact Finset.le_sup (f := fun w => w.supportVerts.card) hw₀
        _ = S₂.card * I₂.sup (fun w => w.supportVerts.card) := by simp
        _ = (I₂.sup (fun w => w.supportVerts.card)) * S₂.card := mul_comm _ _
    have hdiff_le : (Shat \ v.supportVerts).card ≤ (Sbar \ v.supportVerts).card := by
      rw [Finset.card_sdiff_of_subset hvSbar]
      have h1 : (Shat \ v.supportVerts).card ≤ Shat.card :=
        Finset.card_le_card Finset.sdiff_subset
      have h2 : Shat.card ≤ (I₂.sup (fun w => w.supportVerts.card)) *
          ((I₂.image DataVec.dataProj).card *
            (familyL1InfNorm (I.image DataVec.dataProj) + infNorm (DataVec.dataProj v) + 2) ^
              (d + I.card)) :=
        hShat_card.trans (Nat.mul_le_mul_left _ (hS₂_card_le.trans hbound))
      omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hdiff_le
    let e_diff : ↥(Shat \ v.supportVerts) ≃ ↥T := Fintype.equivOfCardEq (by simp [hTcard])
    let Vdom : Finset D := v.supportVerts ∪ Shat
    let Vcod : Finset D := v.supportVerts ∪ T
    have hdisj2 : Disjoint v.supportVerts T :=
      Finset.disjoint_of_subset_right hTsub Finset.disjoint_sdiff
    let f_bij : ↥Vdom ≃ ↥Vcod :=
      { toFun := fun a =>
          if ha : a.1 ∈ v.supportVerts then ⟨a.1, Finset.mem_union_left T ha⟩
          else
            have ha' : a.1 ∈ Shat \ v.supportVerts :=
              Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp a.2).resolve_left ha, ha⟩
            ⟨(e_diff ⟨a.1, ha'⟩).1, Finset.mem_union_right _ (e_diff ⟨a.1, ha'⟩).2⟩
        invFun := fun b =>
          if hb : b.1 ∈ v.supportVerts then ⟨b.1, Finset.mem_union_left Shat hb⟩
          else
            have hb' : b.1 ∈ T := (Finset.mem_union.mp b.2).resolve_left hb
            ⟨(e_diff.symm ⟨b.1, hb'⟩).1,
              Finset.mem_union_right _ (Finset.mem_sdiff.mp (e_diff.symm ⟨b.1, hb'⟩).2).1⟩
        left_inv := fun a => by
          by_cases ha : a.1 ∈ v.supportVerts
          · simp [ha]
          · have ha' : a.1 ∈ Shat \ v.supportVerts :=
              Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp a.2).resolve_left ha, ha⟩
            have hnot : (e_diff ⟨a.1, ha'⟩).1 ∉ v.supportVerts :=
              Finset.disjoint_right.mp hdisj2 (e_diff ⟨a.1, ha'⟩).2
            simp [ha, hnot]
        right_inv := fun b => by
          by_cases hb : b.1 ∈ v.supportVerts
          · simp [hb]
          · have hb' : b.1 ∈ T := (Finset.mem_union.mp b.2).resolve_left hb
            have hnot : (e_diff.symm ⟨b.1, hb'⟩).1 ∉ v.supportVerts :=
              (Finset.mem_sdiff.mp (e_diff.symm ⟨b.1, hb'⟩).2).2
            simp [hb, hnot] }
    obtain ⟨π, hπ⟩ := Hypergraph.exists_perm_extending_finset_equiv f_bij
    have hπ_fix : ∀ α ∈ v.supportVerts, π α = α := fun α hα => by
      have := hπ α (Finset.mem_union_left Shat hα)
      simpa [f_bij, hα] using this
    have hπ_Shat : ∀ α ∈ Shat, π α ∈ Sbar := fun α hα => by
      have := hπ α (Finset.mem_union_right v.supportVerts hα)
      by_cases hvα : α ∈ v.supportVerts
      · rw [show π α = α from hπ_fix α hvα]; exact hvSbar hvα
      · have hmemT : π α ∈ T := by
          have hval : π α = (f_bij ⟨α, Finset.mem_union_right v.supportVerts hα⟩).1 := this
          rw [hval]; simp [f_bij, hvα]
        exact (Finset.mem_sdiff.mp (hTsub hmemT)).1
    have hv_fix : v.permAct π.symm = v := by
      ext x i
      rw [DataVec.permAct_apply]
      by_cases hxv : v x = 0
      · by_cases hxv' : v (permKSet π.symm x) = 0
        · rw [hxv, hxv']
        · exfalso
          have hsub : (permKSet π.symm x).1 ⊆ v.supportVerts := fun α hα =>
            DataVec.mem_supportVerts_iff.mpr ⟨permKSet π.symm x, hα, hxv'⟩
          have hxeq : permKSet π.symm x = x := Subtype.ext (by
            rw [permKSet_val]
            ext α
            simp only [Finset.mem_map, Equiv.toEmbedding_apply]
            constructor
            · rintro ⟨β, hβ, rfl⟩
              have hmem : π.symm β ∈ v.supportVerts := hsub (Finset.mem_map_of_mem _ hβ)
              have hfix := hπ_fix (π.symm β) hmem
              have hβeq : β = π.symm β := by simpa [Equiv.apply_symm_apply] using hfix
              exact hβeq ▸ hβ
            · intro hα
              have hα' : π.symm α ∈ (permKSet π.symm x).1 := Finset.mem_map_of_mem _ hα
              have hfix := hπ_fix (π.symm α) (hsub hα')
              have hαeq : α = π.symm α := by simpa [Equiv.apply_symm_apply] using hfix
              exact ⟨α, hα, hαeq.symm⟩)
          exact hxv' (hxeq.symm ▸ hxv)
      · have hsub : x.1 ⊆ v.supportVerts := fun α hα =>
          DataVec.mem_supportVerts_iff.mpr ⟨x, hα, hxv⟩
        have hxeq : permKSet π.symm x = x := Subtype.ext (by
          rw [permKSet_val]
          ext α
          simp only [Finset.mem_map, Equiv.toEmbedding_apply]
          constructor
          · rintro ⟨β, hβ, rfl⟩
            have hfix : π.symm β = β := π.injective (by simp [hπ_fix β (hsub hβ)])
            rwa [hfix]
          · intro hα
            have hfix : π.symm α = α := π.injective (by simp [hπ_fix α (hsub hα)])
            exact ⟨α, hα, hfix⟩)
        rw [hxeq]
    let permHom : DataVec D k d →+ DataVec D k d :=
      { toFun := fun u => u.permAct π.symm
        map_zero' := by ext a i; simp [DataVec.permAct_apply]
        map_add' := DataVec.permAct_add π.symm }
    have hv_perm : v = (∑ y ∈ S₁, a y • y.permAct π.symm) +
        (∑ w ∈ S₂, b w • w.permAct π.symm) := by
      have h := congrArg permHom hv_eq
      simpa [permHom, hv_fix, map_add, map_sum, map_nsmul] using h
    refine ⟨∑ y ∈ S₁, a y • y.permAct π.symm, ?_, ∑ w ∈ S₂, b w • w.permAct π.symm, ?_, hv_perm⟩
    · refine sum_mem_nSums fun y hy => nsmul_mem_nSums ?_ (a y)
      rcases hS₁ y hy with ⟨y₀, hy₀, σ, rfl⟩
      exact mem_nSums_of_mem ⟨y₀, hy₀, σ * π.symm, (DataVec.permAct_mul σ π.symm y₀).symm⟩
    · refine sum_mem_nSums fun w hw => nsmul_mem_nSums ?_ (b w)
      rcases hS₂ w hw with ⟨w₀, hw₀, σ, rfl⟩
      refine mem_nSums_of_mem
        ⟨⟨w₀, hw₀, σ * π.symm, (DataVec.permAct_mul σ π.symm w₀).symm⟩, ?_⟩
      intro α hα
      rw [DataVec.mem_supportVerts_iff] at hα
      rcases hα with ⟨x, hαx, hxne⟩
      rw [DataVec.permAct_apply] at hxne
      have hmemShat : π.symm α ∈ Shat :=
        Finset.mem_biUnion.mpr ⟨w₀.permAct σ, hw,
          DataVec.mem_supportVerts_iff.mpr
            ⟨permKSet π.symm x, Finset.mem_map_of_mem _ hαx, hxne⟩⟩
      simpa using hπ_Shat (π.symm α) hmemShat
  · rintro ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    have hu₁I : u₁ ∈ nSums (DataVec.permClosure (I : Set (DataVec D k d))) :=
      nSums_mono (fun z hz => by
        rcases hz with ⟨z₀, hz₀, σ, h⟩
        exact ⟨z₀, hpart ▸ Finset.mem_union_left I₂ hz₀, σ, h⟩) hu₁
    have hu₂I : u₂ ∈ nSums (DataVec.permClosure (I : Set (DataVec D k d))) :=
      nSums_mono (fun z hz => by
        rcases hz with ⟨⟨z₀, hz₀, σ, h⟩, _⟩
        exact ⟨z₀, hpart ▸ Finset.mem_union_right I₁ hz₀, σ, h⟩) hu₂
    exact add_mem_nSums hu₁I hu₂I

/-- Corollary of Theorem 11.13 used in Theorem 2.2 (`thm:problem1`):
`v ∈ ℕ-Sums(Perm(I))` iff there exists `u₂ ∈ ℕ-Sums(Ĩ₂)` such that
`v - u₂ ∈ ℤ-Sums(Perm(I₁))`. -/
theorem thm_prob2aux_zSums {D : Type*} [DecidableEq D] {k d : ℕ}
    (I I₁ I₂ : Finset (DataVec D k d))
    (hpart : I = I₁ ∪ I₂)
    (hI₁ : ∀ y ∈ I₁, DataVec.IsReversible (I : Set (DataVec D k d)) y)
    (hI₂ : ∀ w ∈ I₂, ¬ DataVec.IsReversible (I : Set (DataVec D k d)) w)
    (v : DataVec D k d) (Sbar : Finset D) (hvSbar : v.supportVerts ⊆ Sbar)
    (hSbar_card :
      v.supportVerts.card +
        (I₂.sup (fun w => w.supportVerts.card)) *
          ((I₂.image DataVec.dataProj).card *
            (familyL1InfNorm (I.image DataVec.dataProj) + infNorm (DataVec.dataProj v) + 2) ^
              (d + I.card)) ≤ Sbar.card) :
    let I₂tilde : Set (DataVec D k d) :=
      {w ∈ DataVec.permClosure (I₂ : Set (DataVec D k d)) | w.supportVerts ⊆ Sbar}
    v ∈ nSums (DataVec.permClosure (I : Set (DataVec D k d))) ↔
      ∃ u₂ ∈ nSums I₂tilde, v - u₂ ∈ zSums (DataVec.permClosure (I₁ : Set (DataVec D k d))) := by
  intro I₂tilde
  have hmain := thm_prob2aux I I₁ I₂ hpart hI₁ hI₂ v Sbar hvSbar hSbar_card
  dsimp only at hmain
  rw [hmain, nSums_permClosure_reversible_eq_zSums I I₁ I₂ hpart hI₁ hI₂]
  constructor
  · rintro ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    exact ⟨u₂, hu₂, by simpa using hu₁⟩
  · rintro ⟨u₂, hu₂, hsub⟩
    exact ⟨v - u₂, hsub, u₂, hu₂, by abel⟩

end Papers.arxiv_2109_03025

end
