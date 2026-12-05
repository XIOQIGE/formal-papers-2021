module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhaskar Roberts, Mark Zhandry, "Franchised
   Quantum Money", arXiv:2110.09733, https://arxiv.org/abs/2110.09733. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Negligible
public import Papers.arxiv_2110_09733.IsotropicBound
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma `good` for Repaired Goodness Predicate (`main.tex:778-810`)

Proves the three probabilistic ingredients of Lemma `good` (`prob_fresh_indices_small`,
`prob_span_dim_drop`, and `prob_isotropic_intersection_ge` from `IsotropicBound`) and combines them
into the quantitative bound `lemma_good_prob_bound`.
-/

public section

namespace Papers.arxiv_2110_09733

open Finset Matrix Cslib.Crypto Cslib.Probability.PMF
open scoped BigOperators NNReal ENNReal

/-! ### Proof of Lemma `good` (`main.tex:778-810`) for repaired `IsGood` -/

/-- Step 1 of Lemma `good`: with-replacement Chernoff bound via rational MGF `q = 5 / 9`.
When `#S ≤ m / 2` and `8 * t ≤ m`, sampling `t` i.i.d. uniform indices from `Fin m` yields fewer
than `t / 4` fresh indices outside `S` with probability at most `(125 / 144) ^ (t / 4)`. -/
theorem prob_fresh_indices_small {m t : ℕ} (hm : 0 < m) (S : Finset (Fin m))
    (hS : 2 * #S ≤ m) (ht : 8 * t ≤ m) :
    ((@uniformOfFintype (Fin t → Fin m) _ ⟨fun _ => ⟨0, hm⟩⟩).toOuterMeasure
      {f : Fin t → Fin m | 4 * #(Finset.univ.image f \ S) < t}).toReal ≤
      (125 / 144 : ℝ) ^ (t / 4) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  set q : ℝ := 5 / 9
  have hq0 : (0 : ℝ) < q := by norm_num [q]
  have hq1 : q ≤ 1 := by norm_num [q]
  -- Induction on `k ≤ t` for the MGF `𝔼[q ^ #(image f \ S)] ≤ (5 / 6) ^ k`
  have hmgf : ∀ k : ℕ, k ≤ t →
      (∑ f : Fin k → Fin m, q ^ #(Finset.univ.image f \ S)) / (m ^ k : ℝ) ≤ (5 / 6 : ℝ) ^ k := by
    intro k hk
    induction k with
    | zero =>
      simp
    | succ k ih =>
      have hk' : k ≤ t := Nat.le_of_succ_le hk
      let e : (Fin (k + 1) → Fin m) ≃ (Fin k → Fin m) × Fin m :=
        { toFun := fun f => (fun i => f i.castSucc, f (Fin.last k))
          invFun := fun p => Fin.snoc p.1 p.2
          left_inv := fun f => by
            ext i
            refine Fin.lastCases ?_ ?_ i
            · simp
            · intro j; simp
          right_inv := fun ⟨g, x⟩ => by
            ext i
            · simp
            · simp }
      have hsum_eq : ∑ f : Fin (k + 1) → Fin m, q ^ #(Finset.univ.image f \ S) =
          ∑ g : Fin k → Fin m, ∑ x : Fin m,
            q ^ #(insert x (Finset.univ.image g) \ S) := by
        rw [← e.symm.sum_comp, Fintype.sum_prod_type]
        refine sum_congr rfl fun g _ => sum_congr rfl fun x _ => ?_
        congr 2
        ext y
        simp only [mem_sdiff, mem_image, mem_univ, true_and, mem_insert, e]
        constructor
        · rintro ⟨⟨i, hi⟩, hyS⟩
          refine ⟨?_, hyS⟩
          refine Fin.lastCases (fun hi => Or.inl (by simpa using hi.symm))
            (fun j hi => Or.inr ⟨j, by simpa using hi⟩) i hi
        · rintro ⟨hxy | ⟨j, rfl⟩, hyS⟩
          · exact ⟨⟨Fin.last k, by simpa using hxy.symm⟩, hyS⟩
          · exact ⟨⟨j.castSucc, by simp⟩, hyS⟩
      have hinner : ∀ g : Fin k → Fin m,
          ∑ x : Fin m, q ^ #(insert x (Finset.univ.image g) \ S) ≤
            (5 / 6 : ℝ) * m * q ^ #(Finset.univ.image g \ S) := by
        intro g
        set U : Finset (Fin m) := Finset.univ.image g ∪ S
        have hU_card : #U ≤ k + #S := by
          calc #U ≤ #(Finset.univ.image g) + #S := card_union_le _ _
            _ ≤ k + #S := Nat.add_le_add_right (card_image_le.trans (by simp)) _
        have hU_bound : 8 * #U ≤ 5 * m := by omega
        have hpt : ∀ x : Fin m,
            q ^ #(insert x (Finset.univ.image g) \ S) =
              (if x ∈ U then (1 : ℝ) else q) * q ^ #(Finset.univ.image g \ S) := by
          intro x
          by_cases hx : x ∈ U
          · have hset : insert x (Finset.univ.image g) \ S = Finset.univ.image g \ S := by
              ext y
              simp only [mem_sdiff, mem_insert, U, mem_union] at hx ⊢
              rcases hx with hxg | hxS
              · exact ⟨fun ⟨h1, h2⟩ => ⟨h1.elim (fun h => h ▸ hxg) id, h2⟩,
                  fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
              · exact ⟨fun ⟨h1, h2⟩ => ⟨h1.elim (fun h => absurd (h ▸ hxS) h2) id, h2⟩,
                  fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
            simp [hx, hset]
          · have hnot : x ∉ Finset.univ.image g \ S := fun h =>
              hx (mem_union_left S (mem_sdiff.mp h).1)
            have hxS : x ∉ S := fun h => hx (mem_union_right _ h)
            have hset : insert x (Finset.univ.image g) \ S =
                insert x (Finset.univ.image g \ S) := by
              ext y
              simp only [mem_sdiff, mem_insert]
              exact ⟨fun ⟨h1, h2⟩ => h1.elim Or.inl (fun h => Or.inr ⟨h, h2⟩),
                fun h => h.elim (fun h => ⟨Or.inl h, h ▸ hxS⟩) (fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩)⟩
            rw [hset, card_insert_of_notMem hnot, pow_succ',
              ite_eq_right_iff.mpr (fun h => absurd h hx)]
        simp_rw [hpt, ← sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0.le _)
        have hsum_ite : ∑ x : Fin m, (if x ∈ U then (1 : ℝ) else q) =
            (#U : ℝ) * 1 + ((m - #U : ℕ) : ℝ) * q := by
          rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
          congr 2
          · simp
          · have hcomp : #(Finset.univ.filter (fun x : Fin m => x ∉ U)) = m - #U := by
              have hadd := card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
                (p := fun x => x ∈ U)
              simp only [card_univ, Fintype.card_fin] at hadd
              have hfilt : #(Finset.univ.filter (fun x : Fin m => x ∈ U)) = #U := by
                have : Finset.univ.filter (fun x : Fin m => x ∈ U) = U := by ext x; simp
                rw [this]
              omega
            rw [hcomp]
        rw [hsum_ite]
        have hUle : #U ≤ m := by omega
        have hcast : ((m - #U : ℕ) : ℝ) = (m : ℝ) - (#U : ℝ) := Nat.cast_sub hUle
        rw [hcast]
        have hU8 : (8 : ℝ) * (#U : ℝ) ≤ 5 * (m : ℝ) := by exact_mod_cast hU_bound
        dsimp only [q]
        linarith
      rw [hsum_eq]
      have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hmkpos : (0 : ℝ) < (m : ℝ) ^ k := pow_pos hmpos k
      calc (∑ g : Fin k → Fin m, ∑ x : Fin m, q ^ #(insert x (Finset.univ.image g) \ S)) /
              (m ^ (k + 1) : ℝ)
          ≤ (∑ g : Fin k → Fin m, (5 / 6 : ℝ) * m * q ^ #(Finset.univ.image g \ S)) /
              (m ^ (k + 1) : ℝ) := by
            gcongr
            exact hinner _
        _ = (5 / 6 : ℝ) * ((∑ g : Fin k →
          Fin m, q ^ #(Finset.univ.image g \ S)) / (m ^ k : ℝ)) := by
            rw [← mul_sum, pow_succ]
            field_simp
        _ ≤ (5 / 6 : ℝ) * (5 / 6 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left (ih hk') (by norm_num)
        _ = (5 / 6 : ℝ) ^ (k + 1) := (pow_succ' _ k).symm
  -- Apply Markov's inequality on `{f | 4 * #(image f \ S) < t}`
  set E : Finset (Fin t → Fin m) :=
    Finset.univ.filter (fun f => 4 * #(Finset.univ.image f \ S) < t)
  have hprob_eq :
      ((@uniformOfFintype (Fin t → Fin m) _ ⟨fun _ => ⟨0, hm⟩⟩).toOuterMeasure
        {f : Fin t → Fin m | 4 * #(Finset.univ.image f \ S) < t}).toReal =
      (#E : ℝ) / (m ^ t : ℝ) := by
    have hset : ({f : Fin t →
      Fin m | 4 * #(Finset.univ.image f \ S) < t} : Set _) = (E : Set _) := by
      ext f; simp [E]
    rw [hset, PMF.toOuterMeasure_apply_finset, Finset.sum_congr rfl fun _ _ =>
      uniformOfFintype_apply _]
    rw [sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Nat.cast_pow, div_eq_mul_inv]
  rw [hprob_eq]
  have hmtpos : (0 : ℝ) < (m : ℝ) ^ t := pow_pos (Nat.cast_pos.mpr hm) t
  have hmarkov : (#E : ℝ) * q ^ (t / 4) ≤
      ∑ f : Fin t → Fin m, q ^ #(Finset.univ.image f \ S) := by
    calc (#E : ℝ) * q ^ (t / 4)
        = ∑ _f ∈ E, q ^ (t / 4) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ f ∈ E, q ^ #(Finset.univ.image f \ S) := by
          refine sum_le_sum fun f hf => ?_
          have hlt : 4 * #(Finset.univ.image f \ S) < t := (mem_filter.mp hf).2
          have hle : #(Finset.univ.image f \ S) ≤ t / 4 := by omega
          exact pow_le_pow_of_le_one hq0.le hq1 hle
      _ ≤ ∑ f : Fin t → Fin m, q ^ #(Finset.univ.image f \ S) :=
          sum_le_univ_sum_of_nonneg fun _ => pow_nonneg hq0.le _
  have h1 : (#E : ℝ) / (m ^ t : ℝ) ≤ (9 / 5 : ℝ) ^ (t / 4) * (5 / 6 : ℝ) ^ t := by
    have hqpow_pos : (0 : ℝ) < q ^ (t / 4) := pow_pos hq0 _
    have hdiv : (#E : ℝ) / (m ^ t : ℝ) * q ^ (t / 4) ≤ (5 / 6 : ℝ) ^ t := by
      calc (#E : ℝ) / (m ^ t : ℝ) * q ^ (t / 4)
          = (#E : ℝ) * q ^ (t / 4) / (m ^ t : ℝ) := by ring
        _ ≤ (∑ f : Fin t → Fin m, q ^ #(Finset.univ.image f \ S)) / (m ^ t : ℝ) :=
            div_le_div_of_nonneg_right hmarkov hmtpos.le
        _ ≤ (5 / 6 : ℝ) ^ t := hmgf t le_rfl
    have hinv : (q ^ (t / 4))⁻¹ = (9 / 5 : ℝ) ^ (t / 4) := by
      rw [← inv_pow]; norm_num [q]
    calc (#E : ℝ) / (m ^ t : ℝ)
        = (#E : ℝ) / (m ^ t : ℝ) * q ^ (t / 4) * (q ^ (t / 4))⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hqpow_pos.ne', mul_one]
      _ ≤ (5 / 6 : ℝ) ^ t * (9 / 5 : ℝ) ^ (t / 4) := by
          rw [hinv]; exact mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = (9 / 5 : ℝ) ^ (t / 4) * (5 / 6 : ℝ) ^ t := mul_comm _ _
  have h2 : (5 / 6 : ℝ) ^ t ≤ ((5 / 6 : ℝ) ^ 4) ^ (t / 4) := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  calc (#E : ℝ) / (m ^ t : ℝ)
      ≤ (9 / 5 : ℝ) ^ (t / 4) * (5 / 6 : ℝ) ^ t := h1
    _ ≤ (9 / 5 : ℝ) ^ (t / 4) * ((5 / 6 : ℝ) ^ 4) ^ (t / 4) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = ((9 / 5 : ℝ) * (5 / 6 : ℝ) ^ 4) ^ (t / 4) := (mul_pow _ _ _).symm
    _ = (125 / 144 : ℝ) ^ (t / 4) := by norm_num

/-- Step 2 of Lemma `good`: adding `r` i.i.d. uniform vectors from `A` (`dim A = m`) to a
subspace `V₀ ≤ A` fails to increase the dimension by `r` with probability at most
`r * 2 ^ (dim V₀ + r - 1) / 2 ^ m`. -/
theorem prob_span_dim_drop {n : ℕ} (A V₀ : SubspaceZ2 n) (hVA : V₀ ≤ A) (r : ℕ) :
    ((uniformVecTupleInSubspacePMF A r).toOuterMeasure
      {v : Fin r → Vec n |
        Module.finrank (ZMod 2) ↥(V₀ ⊔ Submodule.span (ZMod 2) (Set.range v)) <
          Module.finrank (ZMod 2) V₀ + r}).toReal ≤
      (r : ℝ) * (2 : ℝ) ^ (Module.finrank (ZMod 2) V₀ + r) /
        (2 : ℝ) ^ Module.finrank (ZMod 2) A := by
  classical
  induction r generalizing V₀ with
  | zero =>
    have hempty : {v : Fin 0 → Vec n |
        Module.finrank (ZMod 2) ↥(V₀ ⊔ Submodule.span (ZMod 2) (Set.range v)) <
          Module.finrank (ZMod 2) V₀ + 0} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, add_zero]
      exact Submodule.finrank_mono le_sup_left
    rw [hempty]
    simp
  | succ r ih =>
    let pA := uniformInSubspacePMF A
    let e : (Fin (r + 1) → Vec n) ≃ Vec n × (Fin r → Vec n) :=
      { toFun := fun v => (v 0, fun i => v i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun v => by
          ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
        right_inv := fun ⟨x, g⟩ => by ext <;> simp }
    have hsplit_pmf : uniformVecTupleInSubspacePMF A (r + 1) =
        (pA.bind fun x => (uniformVecTupleInSubspacePMF A r).map (Fin.cons x)) := by
      ext v
      rw [uniformVecTupleInSubspacePMF_apply, Fin.prod_univ_succ, PMF.bind_apply]
      have hterm : ∀ x : Vec n,
          ((uniformVecTupleInSubspacePMF A r).map (Fin.cons x)) v =
            if x = v 0 then uniformVecTupleInSubspacePMF A r (fun i => v i.succ) else 0 := by
        intro x
        rw [PMF.map_apply]
        by_cases hx : x = v 0
        · subst hx
          rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
          rw [tsum_eq_single (fun i : Fin r => v i.succ)]
          · have hv : v = Fin.cons (v 0) (fun i => v i.succ) := (e.left_inv v).symm
            rw [← hv]; simp
          · intro g hg
            have hne : v ≠ Fin.cons (v 0) g := fun h => hg (funext fun i => by
              have := congrFun h i.succ; simpa using this.symm)
            simp [hne]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hx)]
          refine tsum_eq_zero_iff.mpr fun g => ?_
          have hne : v ≠ Fin.cons x g := fun h => hx (by
            have := congrFun h 0; simpa using this.symm)
          simp [hne]
      simp_rw [hterm]
      rw [tsum_eq_single (v 0) (fun x hx => by simp [hx])]
      simp [pA, uniformVecTupleInSubspacePMF_apply]
    set E : Set (Fin (r + 1) → Vec n) :=
      {v | Module.finrank (ZMod 2) ↥(V₀ ⊔ Submodule.span (ZMod 2) (Set.range v)) <
        Module.finrank (ZMod 2) V₀ + (r + 1)}
    rw [hsplit_pmf]
    -- Bound via `PMF.toOuterMeasure_bind_apply`
    have hbind :
        ((pA.bind fun x =>
          (uniformVecTupleInSubspacePMF A r).map (Fin.cons x)).toOuterMeasure E).toReal ≤
        ∑ x ∈ subspaceVecFinset A, (pA x).toReal *
          (((uniformVecTupleInSubspacePMF A r).map (Fin.cons x)).toOuterMeasure E).toReal := by
      rw [PMF.toOuterMeasure_bind_apply]
      have htsum : ∑' x : Vec n,
        pA x * ((uniformVecTupleInSubspacePMF A r).map (Fin.cons x)).toOuterMeasure E =
          ∑ x ∈ subspaceVecFinset A,
            pA x * ((uniformVecTupleInSubspacePMF A r).map (Fin.cons x)).toOuterMeasure E := by
        refine tsum_eq_sum fun x hx => ?_
        have h0 : pA x = 0 := by
          rw [PMF.apply_eq_zero_iff]
          intro hm; exact hx (mem_subspaceVecFinset.mpr (mem_support_uniformInSubspacePMF.mp hm))
        simp [h0]
      rw [htsum, ENNReal.toReal_sum]
      · refine le_of_eq (sum_congr rfl fun x _ => ?_)
        rw [ENNReal.toReal_mul]
      · intro x _
        exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (toOuterMeasure_ne_top _ _)
    refine hbind.trans ?_
    have hcardA_pos : (0 : ℝ) < (2 : ℝ) ^ Module.finrank (ZMod 2) A := by positivity
    have hpx : ∀ x ∈ subspaceVecFinset A,
        (pA x).toReal = ((2 : ℝ) ^ Module.finrank (ZMod 2) A)⁻¹ := by
      intro x hx
      rw [show pA = uniformInSubspacePMF A from rfl, uniformInSubspacePMF_apply]
      simp [mem_subspaceVecFinset.mp hx]
    have hstep : ∀ x ∈ subspaceVecFinset A,
        (((uniformVecTupleInSubspacePMF A r).map (Fin.cons x)).toOuterMeasure E).toReal ≤
          if x ∈ V₀ then 1
          else (r : ℝ) * (2 : ℝ) ^ (Module.finrank (ZMod 2) V₀ + 1 + r) /
            (2 : ℝ) ^ Module.finrank (ZMod 2) A := by
      intro x hx
      by_cases hxV : x ∈ V₀
      · simp only [hxV, ↓reduceIte]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by rw [ENNReal.ofReal_one]; exact toOuterMeasure_le_one _ _)
      · simp only [hxV, ↓reduceIte]
        let V₁ : SubspaceZ2 n := V₀ ⊔ Submodule.span (ZMod 2) {x}
        have hV₁_le : V₁ ≤ A := sup_le hVA (Submodule.span_le.mpr (by
          simpa using mem_subspaceVecFinset.mp hx))
        have hdimV₁ : Module.finrank (ZMod 2) V₁ = Module.finrank (ZMod 2) V₀ + 1 := by
          have hinf : V₀ ⊓ Submodule.span (ZMod 2) {x} = ⊥ := by
            rw [eq_bot_iff]
            intro y hy
            rcases Submodule.mem_span_singleton.mp hy.2 with ⟨c, rfl⟩
            have hz2 : c = 0 ∨ c = 1 := by fin_cases c <;> [exact Or.inl rfl; exact Or.inr rfl]
            rcases hz2 with rfl | rfl
            · simp
            · simp only [one_smul] at hy; exact absurd hy.1 hxV
          have hmod := Submodule.finrank_sup_add_finrank_inf_eq V₀ (Submodule.span (ZMod 2) {x})
          rw [hinf, finrank_bot, add_zero] at hmod
          have hx0 : x ≠ 0 := fun h => hxV (h ▸ V₀.zero_mem)
          rw [finrank_span_singleton hx0] at hmod
          exact hmod
        have hpre : (Fin.cons x ⁻¹' E) =
            {g : Fin r → Vec n |
              Module.finrank (ZMod 2) ↥(V₁ ⊔ Submodule.span (ZMod 2) (Set.range g)) <
                Module.finrank (ZMod 2) V₁ + r} := by
          ext g
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, hdimV₁]
          have hspan_eq : V₀ ⊔ Submodule.span (ZMod 2) (Set.range (Fin.cons x g)) =
              V₁ ⊔ Submodule.span (ZMod 2) (Set.range g) := by
            have hrange : Set.range (Fin.cons x g) = insert x (Set.range g) := by
              ext y
              simp only [Set.mem_range, Set.mem_insert_iff]
              constructor
              · rintro ⟨i, rfl⟩
                refine Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
              · rintro (rfl | ⟨j, rfl⟩)
                · exact ⟨0, rfl⟩
                · exact ⟨j.succ, rfl⟩
            rw [hrange, Set.insert_eq, Submodule.span_union, sup_assoc]
          rw [hspan_eq]
          have hadd : Module.finrank (ZMod 2) V₀ + (r + 1) =
              Module.finrank (ZMod 2) V₀ + 1 + r := by omega
          rw [hadd]
        rw [PMF.toOuterMeasure_map_apply, hpre]
        simpa [hdimV₁] using ih V₁ hV₁_le
    calc ∑ x ∈ subspaceVecFinset A, (pA x).toReal *
            (((uniformVecTupleInSubspacePMF A r).map (Fin.cons x)).toOuterMeasure E).toReal
        ≤ ∑ x ∈ subspaceVecFinset A, ((2 : ℝ) ^ Module.finrank (ZMod 2) A)⁻¹ *
            (if x ∈ V₀ then 1
             else (r : ℝ) * (2 : ℝ) ^ (Module.finrank (ZMod 2) V₀ + 1 + r) /
               (2 : ℝ) ^ Module.finrank (ZMod 2) A) := by
          refine sum_le_sum fun x hx => ?_
          rw [hpx x hx]
          exact mul_le_mul_of_nonneg_left (hstep x hx) (by positivity)
      _ = ((2 : ℝ) ^ Module.finrank (ZMod 2) A)⁻¹ *
            ∑ x ∈ subspaceVecFinset A,
              (if x ∈ V₀ then (1 : ℝ)
               else (r : ℝ) * (2 : ℝ) ^ (Module.finrank (ZMod 2) V₀ + 1 + r) /
                 (2 : ℝ) ^ Module.finrank (ZMod 2) A) := (mul_sum _ _ _).symm
      _ ≤ ((2 : ℝ) ^ Module.finrank (ZMod 2) A)⁻¹ *
            ((2 : ℝ) ^ Module.finrank (ZMod 2) V₀ +
              (2 : ℝ) ^ Module.finrank (ZMod 2) A *
                ((r : ℝ) * (2 : ℝ) ^ (Module.finrank (ZMod 2) V₀ + (r + 1)) /
                  (2 : ℝ) ^ Module.finrank (ZMod 2) A)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          set c : ℝ := (r : ℝ) * (2 : ℝ) ^ (Module.finrank (ZMod 2) V₀ + (r + 1)) /
            (2 : ℝ) ^ Module.finrank (ZMod 2) A
          have hc_nonneg : 0 ≤ c := by positivity
          have hexp : Module.finrank (ZMod 2) V₀ + 1 + r =
            Module.finrank (ZMod 2) V₀ + (r + 1) := by
            omega
          simp_rw [hexp]
          calc ∑ x ∈ subspaceVecFinset A, (if x ∈ V₀ then (1 : ℝ) else c)
              ≤ ∑ x ∈ subspaceVecFinset A, ((if x ∈ V₀ then (1 : ℝ) else 0) + c) := by
                refine sum_le_sum fun x _ => ?_
                split_ifs <;> linarith
            _ = (∑ x ∈ subspaceVecFinset A, if x ∈ V₀ then (1 : ℝ) else 0) +
                  ∑ _x ∈ subspaceVecFinset A, c := sum_add_distrib
            _ = (2 : ℝ) ^ Module.finrank (ZMod 2) V₀ +
                  (2 : ℝ) ^ Module.finrank (ZMod 2) A * c := by
                congr 1
                · rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
                  have hfilt : (subspaceVecFinset A).filter (· ∈ V₀) = subspaceVecFinset V₀ := by
                    ext x
                    simp only [mem_filter, mem_subspaceVecFinset, and_iff_right_iff_imp]
                    exact fun h => hVA h
                  rw [hfilt, card_subspaceVecFinset]; norm_cast
                · rw [sum_const, nsmul_eq_mul, card_subspaceVecFinset]; norm_cast
      _ = ((2 : ℝ) ^ Module.finrank (ZMod 2) V₀ +
            (r : ℝ) * (2 : ℝ) ^ (Module.finrank (ZMod 2) V₀ + (r + 1))) /
            (2 : ℝ) ^ Module.finrank (ZMod 2) A := by
          field_simp
      _ ≤ ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (Module.finrank (ZMod 2) V₀ + (r + 1)) /
            (2 : ℝ) ^ Module.finrank (ZMod 2) A := by
          refine div_le_div_of_nonneg_right ?_ hcardA_pos.le
          have hpow : (2 : ℝ) ^ Module.finrank (ZMod 2) V₀ ≤
              (2 : ℝ) ^ (Module.finrank (ZMod 2) V₀ + (r + 1)) :=
            pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
          push_cast
          linarith


/-- **Lemma `thm:good` (quantitative form, `main.tex:778-810`)** for repaired `IsGood`:
under `n = 2m`, `C * t ≤ m / 2`, and `8 * t ≤ m`, the failure probability of `IsGood C msk`
under `simpleSetupPMF` is bounded by an explicit exponentially decaying sum in `t` and `n`. -/
theorem lemma_good_prob_bound {N m t C : ℕ}
    (hm : 0 < m) (hCt : 2 * (C * t) ≤ m) (ht : 8 * t ≤ m) :
    ((simpleSetupPMF N (2 * m) t (by omega)).toOuterMeasure
      {msk : SimpleMSK N (2 * m) t | ¬ IsGood C msk}).toReal ≤
      2 * ((N - C : ℕ) : ℝ) * ((125 / 144 : ℝ) ^ (t / 4) +
        (((t + 3) / 4 : ℕ) : ℝ) * (2 : ℝ) ^ (C * t + (t + 3) / 4) / (2 : ℝ) ^ m) +
      64 * (2 : ℝ)⁻¹ ^ ((t / 8 + 1) * (t / 8) / 2) := by
  classical
  have : Nonempty (Fin (2 * m / 2)) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hhalf : 2 * m / 2 = m := by omega
  -- Helper: probability of bad V-event for a single honest user `id` given `A` and `I`
  have hV_user : ∀ (k : ℕ) (hk : k = m) [Nonempty (Fin k)]
      (A : SubspaceZ2 (2 * m)) (hA : Module.finrank (ZMod 2) A = m)
      (id : Fin N) (hid : id.1 < N - C),
      ((uniformOfFintype (Fin N → Fin t → Fin k)).bind fun I =>
        (uniformVecTupleInSubspacePMF A k).bind fun v =>
          PMF.pure (I, v)).toOuterMeasure
        {p : (Fin N → Fin t → Fin k) × (Fin k → Vec (2 * m)) |
          let Iadv := (Finset.univ.filter (fun j : Fin N => N - C ≤ j.1)).biUnion
            (fun j => Finset.univ.image (p.1 j))
          let Iid := Finset.univ.image (p.1 id)
          let Vadv := Submodule.span (ZMod 2) (p.2 '' (Iadv : Set (Fin k)))
          let Vid := Submodule.span (ZMod 2) (p.2 '' (Iid : Set (Fin k)))
          ¬ (4 * Module.finrank (ZMod 2) Vadv + t ≤
            4 * Module.finrank (ZMod 2) ↥(Vadv ⊔ Vid))} ≤
      ENNReal.ofReal ((125 / 144 : ℝ) ^ (t / 4) +
        (((t + 3) / 4 : ℕ) : ℝ) * (2 : ℝ) ^ (C * t + (t + 3) / 4) / (2 : ℝ) ^ m) := by
    intro k hk _ A hA id hid
    subst k
    set r : ℕ := (t + 3) / 4
    -- Split `I : Fin N → Fin t → Fin m` into `I_id` and `I_other`
    let eI : (Fin N → Fin t → Fin m) ≃
        (Fin t → Fin m) × ({j : Fin N // j ≠ id} → Fin t → Fin m) :=
      { toFun := fun I => (I id, fun j => I j.1)
        invFun := fun p j => if h : j = id then p.1 else p.2 ⟨j, h⟩
        left_inv := fun I => funext fun j => by by_cases h : j = id <;> simp [h]
        right_inv := fun ⟨f, g⟩ => by
          ext x
          · simp
          · simp [x.2] }
    have hunif_split : uniformOfFintype (Fin N → Fin t → Fin m) =
        (uniformOfFintype ({j : Fin N // j ≠ id} → Fin t → Fin m)).bind fun g =>
          (uniformOfFintype (Fin t → Fin m)).map fun f => eI.symm (f, g) := by
      ext I
      rw [uniformOfFintype_apply, PMF.bind_apply]
      have hterm : ∀ g : {j : Fin N // j ≠ id} → Fin t → Fin m,
          ((uniformOfFintype (Fin t → Fin m)).map fun f => eI.symm (f, g)) I =
            if g = fun j => I j.1 then (Fintype.card (Fin t → Fin m) : ℝ≥0∞)⁻¹ else 0 := by
        intro g
        rw [PMF.map_apply]
        by_cases hg : g = fun j => I j.1
        · subst hg
          rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
          rw [tsum_eq_single (I id)]
          · have heq : eI.symm (I id, fun j => I j.1) = I := eI.left_inv I
            simp [heq, uniformOfFintype_apply]
          · intro f hf
            have hne : I ≠ eI.symm (f, fun j => I j.1) := fun h => hf (by
              have := congrFun h id; simp [eI] at this; exact this.symm)
            simp [hne]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hg)]
          refine tsum_eq_zero_iff.mpr fun f => ?_
          have hne : I ≠ eI.symm (f, g) := fun h => hg (funext fun j => by
            have := congrFun h j.1; simp [eI, j.2] at this; exact this.symm)
          simp [hne]
      simp_rw [hterm]
      rw [tsum_eq_single (fun j => I j.1) (fun g hg => by simp [hg])]
      simp only [↓reduceIte, uniformOfFintype_apply]
      rw [← ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
        (Or.inl (ENNReal.natCast_ne_top _))]
      congr 1
      rw [← Nat.cast_mul, mul_comm, ← Fintype.card_prod, ← Fintype.card_congr eI]
    -- Use `PMF.toOuterMeasure_bind_apply` and bound for each `g`
    rw [hunif_split, PMF.bind_bind]
    rw [PMF.toOuterMeasure_bind_apply]
    have hcard_g : (∑' g : {j : Fin N // j ≠ id} → Fin t → Fin m,
        uniformOfFintype _ g *
          ENNReal.ofReal ((125 / 144 : ℝ) ^ (t / 4) +
            (r : ℝ) * (2 : ℝ) ^ (C * t + r) / (2 : ℝ) ^ m)) =
        ENNReal.ofReal ((125 / 144 : ℝ) ^ (t / 4) +
          (r : ℝ) * (2 : ℝ) ^ (C * t + r) / (2 : ℝ) ^ m) := by
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [← hcard_g]
    refine tsum_le_tsum fun g => mul_le_mul_of_nonneg_left ?_ zero_le
    -- For fixed `g`, `Iadv` depends ONLY on `g` (since `id.1 < N - C`)!
    let Iadv : Finset (Fin m) :=
      (Finset.univ.filter (fun j : Fin N => N - C ≤ j.1)).biUnion
        (fun j => if h : j = id then ∅ else Finset.univ.image (g ⟨j, h⟩))
    have hIadv_eq : ∀ f : Fin t → Fin m,
        (Finset.univ.filter (fun j : Fin N => N - C ≤ j.1)).biUnion
          (fun j => Finset.univ.image (eI.symm (f, g) j)) = Iadv := by
      intro f
      refine Finset.biUnion_congr rfl fun j hj => ?_
      have hjne : j ≠ id := fun h => by
        have := (mem_filter.mp hj).2; subst h; omega
      simp [eI, hjne]
    have hIadv_card : #Iadv ≤ C * t := by
      calc #Iadv
          ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin N => N - C ≤ j.1),
              #(if h : j = id then (∅ : Finset (Fin m)) else Finset.univ.image (g ⟨j, h⟩)) :=
            card_biUnion_le
        _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin N => N - C ≤ j.1), t := by
            refine sum_le_sum fun j _ => ?_
            split_ifs
            · simp
            · exact card_image_le.trans (by simp)
        _ = #(Finset.univ.filter (fun j : Fin N => N - C ≤ j.1)) * t := by
            rw [sum_const, smul_eq_mul]
        _ ≤ C * t := by
            refine Nat.mul_le_mul_right t ?_
            have hsub : (Finset.univ.filter (fun j : Fin N => N - C ≤ j.1)).image
                (fun j : Fin N => j.1 - (N - C)) ⊆ Finset.range C := by
              intro k hk
              rcases mem_image.mp hk with ⟨j, hj, rfl⟩
              have := (mem_filter.mp hj).2
              exact mem_range.mpr (by omega)
            have hinj : Set.InjOn (fun j : Fin N => j.1 - (N - C))
                ((Finset.univ.filter (fun j : Fin N => N - C ≤ j.1) : Finset _) : Set _) := by
              intro i hi j hj h
              have hi' := (mem_filter.mp hi).2
              have hj' := (mem_filter.mp hj).2
              dsimp only at h
              exact Fin.ext (by omega)
            calc #(Finset.univ.filter (fun j : Fin N => N - C ≤ j.1))
                = #((Finset.univ.filter (fun j : Fin N => N - C ≤ j.1)).image
                    (fun j : Fin N => j.1 - (N - C))) := (card_image_of_injOn hinj).symm
              _ ≤ #(Finset.range C) := card_le_card hsub
              _ = C := card_range C
    -- Bound over `f`: either `#(image f \ Iadv) < r` (prob ≤ (125/144)^(t/4)), or `≥ r`,
    -- in which case for fixed `f`, picking `r` fresh indices gives prob ≤ r * 2^(C*t + r) / 2^m!
    rw [PMF.bind_map, PMF.toOuterMeasure_bind_apply]
    set p1 : ℝ := (125 / 144 : ℝ) ^ (t / 4)
    set p2 : ℝ := (r : ℝ) * (2 : ℝ) ^ (C * t + r) / (2 : ℝ) ^ m
    have hstep_f : ∀ f : Fin t → Fin m,
        ((uniformVecTupleInSubspacePMF A m).bind fun v =>
            PMF.pure (eI.symm (f, g), v)).toOuterMeasure
          {p | let Ia := (Finset.univ.filter (fun j : Fin N => N - C ≤ j.1)).biUnion
                 (fun j => Finset.univ.image (p.1 j))
               let Ii := Finset.univ.image (p.1 id)
               let Va := Submodule.span (ZMod 2) (p.2 '' (Ia : Set (Fin m)))
               let Vi := Submodule.span (ZMod 2) (p.2 '' (Ii : Set (Fin m)))
               ¬ (4 * Module.finrank (ZMod 2) Va + t ≤
                 4 * Module.finrank (ZMod 2) ↥(Va ⊔ Vi))} ≤
          (if 4 * #(Finset.univ.image f \ Iadv) < t then 1 else ENNReal.ofReal p2) := by
      intro f
      split_ifs with hsmall
      · exact toOuterMeasure_le_one _ _
      · -- Here `4 * #(image f \ Iadv) ≥ t`, so `r = (t + 3) / 4 ≤ #(image f \ Iadv)`
        have hr_le : r ≤ #(Finset.univ.image f \ Iadv) := by omega
        obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hr_le
        have hRdisj : Disjoint R Iadv :=
          Disjoint.mono_left hRsub disjoint_sdiff_self_left
        have hRsub_f : R ⊆ Finset.univ.image f := hRsub.trans sdiff_subset
        let eR : Fin r ≃ R := (Fintype.equivFinOfCardEq (by simp [hRcard])).symm
        -- Condition on the coordinates of `v` outside `R`!
        let splitV : (Fin m → Vec (2 * m)) ≃
            (Fin r → Vec (2 * m)) × ({i : Fin m // i ∉ R} → Vec (2 * m)) :=
          { toFun := fun v => (fun k => v (eR k).1, fun i => v i.1)
            invFun := fun p i => if h : i ∈ R then p.1 (eR.symm ⟨i, h⟩) else p.2 ⟨i, h⟩
            left_inv := fun v => funext fun i => by
              by_cases h : i ∈ R <;> simp [h]
            right_inv := fun ⟨v1, v2⟩ => by
              ext k
              · simp [(eR k).2]
              · simp [k.2] }
        have hpi_split : uniformVecTupleInSubspacePMF A m =
            (Cslib.Probability.PMF.pi (fun _ : {i : Fin m // i ∉ R} => uniformInSubspacePMF A)).bind
              fun vRest =>
                (uniformVecTupleInSubspacePMF A r).map fun vR => splitV.symm (vR, vRest) := by
          ext v
          rw [uniformVecTupleInSubspacePMF_apply, PMF.bind_apply]
          have hterm : ∀ vRest : {i : Fin m // i ∉ R} → Vec (2 * m),
              ((uniformVecTupleInSubspacePMF A r).map fun vR => splitV.symm (vR, vRest)) v =
                if vRest = fun i => v i.1 then
                  uniformVecTupleInSubspacePMF A r (fun k => v (eR k).1)
                else 0 := by
            intro vRest
            rw [PMF.map_apply]
            by_cases hv : vRest = fun i => v i.1
            · subst hv
              rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
              rw [tsum_eq_single (fun k => v (eR k).1)]
              · have heq : splitV.symm (fun k => v (eR k).1, fun i => v i.1) = v :=
                  splitV.left_inv v
                simp [heq]
              · intro vR hvR
                have hne : v ≠ splitV.symm (vR, fun i => v i.1) := fun h => hvR (funext fun k => by
                  have := congrFun h (eR k).1
                  simp [splitV, (eR k).2] at this; exact this.symm)
                simp [hne]
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hv)]
              refine tsum_eq_zero_iff.mpr fun vR => ?_
              have hne : v ≠ splitV.symm (vR, vRest) := fun h => hv (funext fun i => by
                have := congrFun h i.1; simp [splitV, i.2] at this; exact this.symm)
              simp [hne]
          simp_rw [hterm]
          rw [tsum_eq_single (fun i => v i.1) (fun vRest hv => by simp [hv])]
          simp only [↓reduceIte, pi_apply, uniformVecTupleInSubspacePMF_apply]
          have hprod : ∏ i : Fin m, uniformInSubspacePMF A (v i) =
              (∏ i : {i : Fin m // i ∉ R}, uniformInSubspacePMF A (v i.1)) *
              (∏ k : Fin r, uniformInSubspacePMF A (v (eR k).1)) := by
            rw [← prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin m => i ∉ R)]
            congr 1
            · refine Finset.prod_bij (fun i hi => ⟨i, (mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
              · intro _ _; exact mem_univ _
              · intro i₁ _ i₂ _ h; exact congrArg Subtype.val h
              · intro i _; exact ⟨i.1, mem_filter.mpr ⟨mem_univ _, i.2⟩, rfl⟩
              · intro _ _; rfl
            · refine Finset.prod_bij (fun i hi => eR.symm ⟨i, by simpa using (mem_filter.mp hi).2⟩)
                ?_ ?_ ?_ ?_
              · intro _ _; exact mem_univ _
              · intro i₁ hi₁ i₂ hi₂ h
                have h' := congrArg (fun k => (eR k).1) h
                simpa using h'
              · intro k _
                exact ⟨(eR k).1, mem_filter.mpr ⟨mem_univ _, by simp [(eR k).2]⟩, by simp⟩
              · intro i hi; simp
          exact hprod
        rw [hpi_split, PMF.bind_bind, PMF.toOuterMeasure_bind_apply]
        have hconst_p2 : (∑' vRest : {i : Fin m // i ∉ R} → Vec (2 * m),
            Cslib.Probability.PMF.pi (fun _ => uniformInSubspacePMF A) vRest * ENNReal.ofReal p2) =
            ENNReal.ofReal p2 := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        rw [← hconst_p2]
        refine tsum_le_tsum fun vRest => ?_
        by_cases hsupp : vRest ∈ (Cslib.Probability.PMF.pi
            (fun _ : {i : Fin m // i ∉ R} => uniformInSubspacePMF A)).support
        · refine mul_le_mul_of_nonneg_left ?_ zero_le
          have hvRestA : ∀ i : {i : Fin m // i ∉ R}, vRest i ∈ A := fun i =>
            mem_support_uniformInSubspacePMF.mp ((mem_support_pi_iff _ vRest).mp hsupp i)
          let V₀ : SubspaceZ2 (2 * m) :=
            Submodule.span (ZMod 2)
              ((fun i : {i : Fin m // i ∉ R} => vRest i) ''
                ((Finset.univ.filter (fun i : {i : Fin m // i ∉ R} => i.1 ∈ Iadv)) : Set _))
          have hV₀_le_A : V₀ ≤ A := by
            refine Submodule.span_le.mpr ?_
            rintro _ ⟨i, _, rfl⟩; exact hvRestA i
          have hdimV₀_le : Module.finrank (ZMod 2) V₀ ≤ C * t := by
            refine (finrank_span_image_le _ _).trans ?_
            have hinj : Function.Injective (fun i : {i : Fin m // i ∉ R} => i.1) :=
              Subtype.val_injective
            have hsub : (Finset.univ.filter
                (fun i : {i : Fin m // i ∉ R} => i.1 ∈ Iadv)).image Subtype.val ⊆
                Iadv := by
              intro x hx; rcases mem_image.mp hx with ⟨i, hi, rfl⟩; exact (mem_filter.mp hi).2
            calc #(Finset.univ.filter (fun i : {i : Fin m // i ∉ R} => i.1 ∈ Iadv))
                = #((Finset.univ.filter
                  (fun i : {i : Fin m // i ∉ R} => i.1 ∈ Iadv)).image Subtype.val) :=
                  (card_image_of_injective _ hinj).symm
              _ ≤ #Iadv := card_le_card hsub
              _ ≤ C * t := hIadv_card
          have hmap_eq :
              (((uniformVecTupleInSubspacePMF A r).map fun vR => splitV.symm (vR, vRest)).bind
                fun v => PMF.pure (eI.symm (f, g), v)) =
              (uniformVecTupleInSubspacePMF A r).map
                (fun vR => (eI.symm (f, g), splitV.symm (vR, vRest))) := by
            rw [PMF.bind_map]; rfl
          rw [hmap_eq, PMF.toOuterMeasure_map_apply]
          have hsub_ev :
              ((fun vR : Fin r → Vec (2 * m) => (eI.symm (f, g), splitV.symm (vR, vRest))) ⁻¹'
                {p | let Ia := (Finset.univ.filter (fun j : Fin N => N - C ≤ j.1)).biUnion
                       (fun j => Finset.univ.image (p.1 j))
                     let Ii := Finset.univ.image (p.1 id)
                     let Va := Submodule.span (ZMod 2) (p.2 '' (Ia : Set (Fin m)))
                     let Vi := Submodule.span (ZMod 2) (p.2 '' (Ii : Set (Fin m)))
                     ¬ (4 * Module.finrank (ZMod 2) Va + t ≤
                       4 * Module.finrank (ZMod 2) ↥(Va ⊔ Vi))}) ⊆
              {vR : Fin r → Vec (2 * m) |
                Module.finrank (ZMod 2) ↥(V₀ ⊔ Submodule.span (ZMod 2) (Set.range vR)) <
                  Module.finrank (ZMod 2) V₀ + r} := by
            intro vR hvR
            simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hvR ⊢
            have hVa_eq : Submodule.span (ZMod 2)
                (splitV.symm (vR, vRest) '' ((Iadv : Finset (Fin m)) : Set (Fin m))) = V₀ := by
              congr 1
              ext y
              simp only [Set.mem_image, Finset.mem_coe, mem_filter, mem_univ, true_and]
              constructor
              · rintro ⟨i, hi, rfl⟩
                have hnotR : i ∉ R := Finset.disjoint_right.mp hRdisj hi
                exact ⟨⟨i, hnotR⟩, hi, by simp [splitV, hnotR]⟩
              · rintro ⟨⟨i, hnotR⟩, hi, rfl⟩
                exact ⟨i, hi, by simp [splitV, hnotR]⟩
            have hR_le_Vi : Submodule.span (ZMod 2) (Set.range vR) ≤
                Submodule.span (ZMod 2)
                  (splitV.symm (vR, vRest) '' ((Finset.univ.image (eI.symm (f,
                    g) id) : Finset (Fin m)) : Set (Fin m))) := by
              refine Submodule.span_le.mpr ?_
              rintro _ ⟨k, rfl⟩
              apply Submodule.subset_span
              refine ⟨(eR k).1, ?_, ?_⟩
              · have hf_eq : eI.symm (f, g) id = f := by simp [eI]
                rw [hf_eq]
                exact hRsub_f (eR k).2
              · simp [splitV, (eR k).2]
            rw [hIadv_eq f, hVa_eq] at hvR
            have hmono : Module.finrank (ZMod 2) ↥(V₀ ⊔ Submodule.span (ZMod 2) (Set.range vR)) ≤
                Module.finrank (ZMod 2) ↥(V₀ ⊔ Submodule.span (ZMod 2)
                  (splitV.symm (vR, vRest) '' ((Finset.univ.image (eI.symm (f,
                    g) id) : Finset (Fin m)) : Set (Fin m)))) :=
              Submodule.finrank_mono (sup_le_sup_left hR_le_Vi V₀)
            omega
          refine ((uniformVecTupleInSubspacePMF A r).toOuterMeasure.mono hsub_ev).trans ?_
          change (uniformVecTupleInSubspacePMF A r).toOuterMeasure _ ≤ ENNReal.ofReal p2
          rw [ENNReal.le_ofReal_iff_toReal_le (toOuterMeasure_ne_top _ _)
            (by dsimp only [p2]; positivity)]
          refine (prob_span_dim_drop A V₀ hV₀_le_A r).trans ?_
          rw [hA]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hdimV₀_le r)
        · have h0 : Cslib.Probability.PMF.pi
              (fun _ : {i : Fin m // i ∉ R} => uniformInSubspacePMF A) vRest = 0 :=
            (PMF.apply_eq_zero_iff _ _).mpr hsupp
          simp [h0]
    calc ∑' f : Fin t → Fin m,
            uniformOfFintype (Fin t → Fin m) f *
              ((uniformVecTupleInSubspacePMF A m).bind fun v =>
                PMF.pure (eI.symm (f, g), v)).toOuterMeasure _
        ≤ ∑' f : Fin t → Fin m,
            uniformOfFintype (Fin t → Fin m) f *
              (if 4 * #(Finset.univ.image f \ Iadv) < t then 1 else ENNReal.ofReal p2) :=
          tsum_le_tsum fun f => mul_le_mul_of_nonneg_left (hstep_f f) zero_le
      _ ≤ ∑' f : Fin t → Fin m,
            uniformOfFintype (Fin t → Fin m) f *
              ((if 4 * #(Finset.univ.image f \ Iadv) < t then 1 else 0) + ENNReal.ofReal p2) := by
          refine tsum_le_tsum fun f => mul_le_mul_of_nonneg_left ?_ zero_le
          split_ifs <;> simp
      _ = (uniformOfFintype (Fin t → Fin m)).toOuterMeasure
            {f : Fin t → Fin m | 4 * #(Finset.univ.image f \ Iadv) < t} +
          ENNReal.ofReal p2 := by
          simp_rw [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          congr 1
          rw [PMF.toOuterMeasure_apply]
          refine tsum_congr fun f => ?_
          by_cases h : 4 * #(Finset.univ.image f \ Iadv) < t <;> simp [Set.indicator, h]
      _ ≤ ENNReal.ofReal p1 + ENNReal.ofReal p2 := by
          gcongr
          rw [ENNReal.le_ofReal_iff_toReal_le (toOuterMeasure_ne_top _ _) (by positivity)]
          exact prob_fresh_indices_small hm Iadv (by omega) ht
      _ = ENNReal.ofReal (p1 + p2) := (ENNReal.ofReal_add (by positivity) (by positivity)).symm
  -- Now union bound over all honest users `id < N - C` (both `V` and `W`) + isotropic event!
  set pU : ℝ := (125 / 144 : ℝ) ^ (t / 4) +
    (((t + 3) / 4 : ℕ) : ℝ) * (2 : ℝ) ^ (C * t + (t + 3) / 4) / (2 : ℝ) ^ m
  set pIso : ℝ := 64 * (2 : ℝ)⁻¹ ^ ((t / 8 + 1) * (t / 8) / 2)
  have hRHS_nonneg : 0 ≤ 2 * ((N - C : ℕ) : ℝ) * pU + pIso := by positivity
  rw [← ENNReal.le_ofReal_iff_toReal_le (toOuterMeasure_ne_top _ _) hRHS_nonneg]
  rw [simpleSetupPMF_toOuterMeasure]
  have hbound_A : ∀ A : SubspaceZ2 (2 * m),
      uniformSubspacePMF (2 * m) (2 * m / 2) (Nat.div_le_self _ 2) A *
        (if hA : Module.finrank (ZMod 2) A = 2 * m / 2 then
          ((uniformOfFintype (Fin N → Fin t → Fin (2 * m / 2))).bind fun I =>
            (uniformOfFintype (Fin N → Fin t → Fin (2 * m / 2))).bind fun J =>
              (uniformVecTupleInSubspacePMF A (2 * m / 2)).bind fun v =>
                (uniformVecTupleInSubspacePMF (orthComplement A) (2 * m / 2)).bind fun w =>
                  if hv : ∀ i, v i ∈ A then
                    if hw : ∀ j, w j ∈ orthComplement A then
                      PMF.pure (SimpleMSK.mk A hA v hv w hw I J)
                    else
                      PMF.pure ⟨A, hA, fun _ => 0, fun _ => A.zero_mem,
                        fun _ => 0, fun _ => (orthComplement A).zero_mem, I, J⟩
                  else
                    PMF.pure ⟨A, hA, fun _ => 0, fun _ => A.zero_mem,
                      fun _ => 0, fun _ => (orthComplement A).zero_mem, I, J⟩).toOuterMeasure
            {msk | ¬ IsGood C msk}
        else 0) ≤
      uniformSubspacePMF (2 * m) (2 * m / 2) (Nat.div_le_self _ 2) A *
        ((if t / 8 + 1 ≤ Module.finrank (ZMod 2) ↥(A ⊓ orthComplement A) then 1 else 0) +
          ENNReal.ofReal (2 * ((N - C : ℕ) : ℝ) * pU)) := by
    intro A
    by_cases hA_supp : A ∈ (uniformSubspacePMF (2 * m) (2 * m / 2) (Nat.div_le_self _ 2)).support
    · refine mul_le_mul_of_nonneg_left ?_ zero_le
      have hA : Module.finrank (ZMod 2) A = 2 * m / 2 :=
        (mem_support_uniformSubspacePMF _).mp hA_supp
      simp only [hA, ↓reduceDIte]
      by_cases hiso : t / 8 + 1 ≤ Module.finrank (ZMod 2) ↥(A ⊓ orthComplement A)
      · simp only [hiso, ↓reduceIte]
        exact (toOuterMeasure_le_one _ _).trans le_self_add
      · simp only [hiso, ↓reduceIte, zero_add]
        have hiso_ok : 8 * Module.finrank (ZMod 2) ↥(A ⊓ orthComplement A) ≤ t := by omega
        -- Here `¬ IsGood C msk` implies `¬ IsGoodLiteral C msk`, so union bound over `id < N - C`!
        let P_A : PMF (SimpleMSK N (2 * m) t) :=
          (uniformOfFintype (Fin N → Fin t → Fin (2 * m / 2))).bind fun I =>
            (uniformOfFintype (Fin N → Fin t → Fin (2 * m / 2))).bind fun J =>
              (uniformVecTupleInSubspacePMF A (2 * m / 2)).bind fun v =>
                (uniformVecTupleInSubspacePMF (orthComplement A) (2 * m / 2)).bind fun w =>
                  if hv : ∀ i, v i ∈ A then
                    if hw : ∀ j, w j ∈ orthComplement A then
                      PMF.pure (SimpleMSK.mk A hA v hv w hw I J)
                    else
                      PMF.pure ⟨A, hA, fun _ => 0, fun _ => A.zero_mem,
                        fun _ => 0, fun _ => (orthComplement A).zero_mem, I, J⟩
                  else
                    PMF.pure ⟨A, hA, fun _ => 0, fun _ => A.zero_mem,
                      fun _ => 0, fun _ => (orthComplement A).zero_mem, I, J⟩
        let HUsers : Finset (Fin N) := Finset.univ.filter (fun id : Fin N => id.1 < N - C)
        have hcard_HU : #HUsers = N - C := by
          have hinj := Fin.val_injective (n := N)
          have himg : HUsers.image Fin.val = Finset.range (N - C) := by
            ext k
            simp only [mem_image, HUsers, mem_filter, mem_univ, true_and, mem_range]
            exact ⟨fun ⟨id, hid, h⟩ => h ▸ hid, fun hk => ⟨⟨k, by omega⟩, hk, rfl⟩⟩
          rw [← card_image_of_injective HUsers hinj, himg, card_range]
        have hsub_union : {msk : SimpleMSK N (2 * m) t | ¬ IsGood C msk} ∩ P_A.support ⊆
            (⋃ id ∈ HUsers, {msk | ¬ (4 * Module.finrank (ZMod 2) (advSubspaceV C msk) + t ≤
              4 * Module.finrank (ZMod 2) ↥(advSubspaceV C msk ⊔ userSubspaceV msk id))}) ∪
            (⋃ id ∈ HUsers, {msk | ¬ (4 * Module.finrank (ZMod 2) (advSubspaceW C msk) + t ≤
              4 * Module.finrank (ZMod 2) ↥(advSubspaceW C msk ⊔ userSubspaceW msk id))}) := by
          intro msk ⟨hnot, hsupp⟩
          have hmskA : msk.A = A := by
            simp only [P_A, PMF.mem_support_bind_iff] at hsupp
            rcases hsupp with ⟨_, _, _, _, _, _, _, _, h⟩
            split_ifs at h <;> simp only [PMF.mem_support_pure_iff] at h <;> rw [h]
          have hnotLit : ¬ IsGoodLiteral C msk := fun hL =>
            hnot (IsGood.intro hL (by rw [hmskA]; exact hiso_ok))
          rw [isGoodLiteral_iff] at hnotLit
          push Not at hnotLit
          rcases hnotLit with ⟨id, hid, hVW⟩
          by_cases hV : 4 * Module.finrank (ZMod 2) (advSubspaceV C msk) + t ≤
              4 * Module.finrank (ZMod 2) ↥(advSubspaceV C msk ⊔ userSubspaceV msk id)
          · exact Or.inr
              (Set.mem_biUnion (mem_filter.mpr ⟨mem_univ _, hid⟩) (not_le_of_gt (hVW hV)))
          · exact Or.inl (Set.mem_biUnion (mem_filter.mpr ⟨mem_univ _, hid⟩) hV)
        have hstep_union : P_A.toOuterMeasure {msk | ¬ IsGood C msk} ≤
            (∑ id ∈ HUsers, P_A.toOuterMeasure
              {msk | ¬ (4 * Module.finrank (ZMod 2) (advSubspaceV C msk) + t ≤
                4 * Module.finrank (ZMod 2) ↥(advSubspaceV C msk ⊔ userSubspaceV msk id))}) +
            (∑ id ∈ HUsers, P_A.toOuterMeasure
              {msk | ¬ (4 * Module.finrank (ZMod 2) (advSubspaceW C msk) + t ≤
                4 * Module.finrank (ZMod 2) ↥(advSubspaceW C msk ⊔ userSubspaceW msk id))}) := by
          have h1 : P_A.toOuterMeasure {msk | ¬ IsGood C msk} =
              P_A.toOuterMeasure ({msk | ¬ IsGood C msk} ∩ P_A.support) := by
            rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
            refine tsum_congr fun msk => ?_
            by_cases hs : msk ∈ P_A.support
            · simp [Set.indicator, hs]
            · rw [PMF.mem_support_iff, not_not] at hs
              simp [Set.indicator, hs]
          rw [h1]
          refine (P_A.toOuterMeasure.mono hsub_union).trans ?_
          change P_A.toOuterMeasure _ ≤ _
          refine (MeasureTheory.measure_union_le _ _).trans ?_
          exact add_le_add (MeasureTheory.measure_biUnion_finset_le _ _)
            (MeasureTheory.measure_biUnion_finset_le _ _)
        -- Marginalize `P_A` onto `(I, v)` for V-events and `(J, w)` for W-events
        have hV_marg : ∀ id ∈ HUsers,
            P_A.toOuterMeasure
              {msk | ¬ (4 * Module.finrank (ZMod 2) (advSubspaceV C msk) + t ≤
                4 * Module.finrank (ZMod 2) ↥(advSubspaceV C msk ⊔ userSubspaceV msk id))} ≤
              ENNReal.ofReal pU := by
          intro id hid
          have hid_lt : id.1 < N - C := (mem_filter.mp hid).2
          have hP_proj : P_A.map (fun msk : SimpleMSK N (2 * m) t => (msk.I, msk.v)) =
              (uniformOfFintype (Fin N → Fin t → Fin (2 * m / 2))).bind fun I =>
                (uniformVecTupleInSubspacePMF A (2 * m / 2)).bind fun v => PMF.pure (I, v) := by
            simp only [P_A, PMF.map_bind]
            have h1 : ∀ I : Fin N → Fin t → Fin (2 * m / 2),
                ((uniformOfFintype (Fin N → Fin t → Fin (2 * m / 2))).bind fun J =>
                  (uniformVecTupleInSubspacePMF A (2 * m / 2)).bind fun v =>
                    (uniformVecTupleInSubspacePMF (orthComplement A) (2 * m / 2)).bind fun w =>
                      (if hv : ∀ i, v i ∈ A then
                        if hw : ∀ j, w j ∈ orthComplement A then
                          PMF.pure (SimpleMSK.mk A hA v hv w hw I J)
                        else
                          PMF.pure (SimpleMSK.mk A hA (fun _ => 0) (fun _ => A.zero_mem)
                            (fun _ => 0) (fun _ => (orthComplement A).zero_mem) I J)
                      else
                        PMF.pure (SimpleMSK.mk A hA (fun _ => 0) (fun _ => A.zero_mem)
                          (fun _ => 0) (fun _ => (orthComplement A).zero_mem) I J)).map
                      fun msk : SimpleMSK N (2 * m) t => (msk.I, msk.v)) =
                (uniformVecTupleInSubspacePMF A (2 * m / 2)).bind fun v => PMF.pure (I, v) := by
              intro I
              have hinner : ∀ J,
                  ((uniformVecTupleInSubspacePMF A (2 * m / 2)).bind fun v =>
                    (uniformVecTupleInSubspacePMF (orthComplement A) (2 * m / 2)).bind fun w =>
                      (if hv : ∀ i, v i ∈ A then
                        if hw : ∀ j, w j ∈ orthComplement A then
                          PMF.pure (SimpleMSK.mk A hA v hv w hw I J)
                        else
                          PMF.pure (SimpleMSK.mk A hA (fun _ => 0) (fun _ => A.zero_mem)
                            (fun _ => 0) (fun _ => (orthComplement A).zero_mem) I J)
                      else
                        PMF.pure (SimpleMSK.mk A hA (fun _ => 0) (fun _ => A.zero_mem)
                          (fun _ => 0) (fun _ => (orthComplement A).zero_mem) I J)).map
                      fun msk : SimpleMSK N (2 * m) t => (msk.I, msk.v)) =
                  (uniformVecTupleInSubspacePMF A (2 * m / 2)).bind fun v => PMF.pure (I, v) := by
                intro J
                refine bind_congr_on_support _ _ _ fun v hv_supp => ?_
                have hv : ∀ i, v i ∈ A := fun i => by
                  by_contra hni
                  apply (PMF.mem_support_iff _ _).mp hv_supp
                  rw [uniformVecTupleInSubspacePMF_apply]
                  exact Finset.prod_eq_zero (mem_univ i)
                    (by rw [uniformInSubspacePMF_apply]; simp [hni])
                have hconst : ((uniformVecTupleInSubspacePMF (orthComplement A) (2 * m / 2)).bind
                    fun w => (if hv' : ∀ i, v i ∈ A then
                      if hw : ∀ j, w j ∈ orthComplement A then
                        PMF.pure (SimpleMSK.mk A hA v hv' w hw I J)
                      else
                        PMF.pure (SimpleMSK.mk A hA (fun _ => 0) (fun _ => A.zero_mem)
                          (fun _ => 0) (fun _ => (orthComplement A).zero_mem) I J)
                    else
                      PMF.pure (SimpleMSK.mk A hA (fun _ => 0) (fun _ => A.zero_mem)
                        (fun _ => 0) (fun _ => (orthComplement A).zero_mem) I J)).map
                      fun msk : SimpleMSK N (2 * m) t => (msk.I, msk.v)) =
                    (uniformVecTupleInSubspacePMF (orthComplement A) (2 * m / 2)).bind
                      fun _ => PMF.pure (I, v) := by
                  refine bind_congr_on_support _ _ _ fun w hw_supp => ?_
                  have hw : ∀ j, w j ∈ orthComplement A := fun j => by
                    by_contra hnj
                    apply (PMF.mem_support_iff _ _).mp hw_supp
                    rw [uniformVecTupleInSubspacePMF_apply]
                    exact Finset.prod_eq_zero (mem_univ j)
                      (by rw [uniformInSubspacePMF_apply]; simp [hnj])
                  rw [dite_eq_left_of_eq_true (eq_true hv),
                    dite_eq_left_of_eq_true (eq_true hw), PMF.pure_map]
                rw [hconst, PMF.bind_const]
              have hJ : ((uniformOfFintype (Fin N → Fin t → Fin (2 * m / 2))).bind fun J =>
                  (uniformVecTupleInSubspacePMF A (2 * m / 2)).bind fun v => PMF.pure (I, v)) =
                  (uniformVecTupleInSubspacePMF A (2 * m / 2)).bind fun v => PMF.pure (I, v) :=
                PMF.bind_const _ _
              rw [← hJ]
              exact bind_congr_on_support _ _ _ fun J _ => hinner J
            exact bind_congr_on_support _ _ _ fun I _ => h1 I
          let EV : Set ((Fin N → Fin t → Fin (2 * m / 2)) × (Fin (2 * m / 2) → Vec (2 * m))) :=
            {p | let Iadv := (Finset.univ.filter (fun j : Fin N => N - C ≤ j.1)).biUnion
                   (fun j => Finset.univ.image (p.1 j))
                 let Iid := Finset.univ.image (p.1 id)
                 let Vadv := Submodule.span (ZMod 2) (p.2 '' (Iadv : Set (Fin (2 * m / 2))))
                 let Vid := Submodule.span (ZMod 2) (p.2 '' (Iid : Set (Fin (2 * m / 2))))
                 ¬ (4 * Module.finrank (ZMod 2) Vadv + t ≤
                   4 * Module.finrank (ZMod 2) ↥(Vadv ⊔ Vid))}
          have hpre := PMF.toOuterMeasure_map_apply (p := P_A)
            (fun msk : SimpleMSK N (2 * m) t => (msk.I, msk.v)) EV
          rw [hP_proj] at hpre
          have heq_set :
              {msk : SimpleMSK N (2 * m) t |
                ¬ (4 * Module.finrank (ZMod 2) (advSubspaceV C msk) + t ≤
                  4 * Module.finrank (ZMod 2) ↥(advSubspaceV C msk ⊔ userSubspaceV msk id))} =
              (fun msk : SimpleMSK N (2 * m) t => (msk.I, msk.v)) ⁻¹' EV := by
            ext msk
            simp only [EV, Set.mem_preimage, Set.mem_ofPred_eq]
            rw [advSubspaceV_eq, userSubspaceV_eq]
          rw [heq_set, ← hpre]
          exact hV_user (2 * m / 2) hhalf A (by omega) id hid_lt
        have hW_marg : ∀ id ∈ HUsers,
            P_A.toOuterMeasure
              {msk | ¬ (4 * Module.finrank (ZMod 2) (advSubspaceW C msk) + t ≤
                4 * Module.finrank (ZMod 2) ↥(advSubspaceW C msk ⊔ userSubspaceW msk id))} ≤
              ENNReal.ofReal pU := by
          intro id hid
          have hid_lt : id.1 < N - C := (mem_filter.mp hid).2
          have hAp : Module.finrank (ZMod 2) (orthComplement A) = m := by
            have := finrank_add_finrank_orthComplement A; omega
          have hP_proj : P_A.map (fun msk : SimpleMSK N (2 * m) t => (msk.J, msk.w)) =
              (uniformOfFintype (Fin N → Fin t → Fin (2 * m / 2))).bind fun J =>
                (uniformVecTupleInSubspacePMF (orthComplement A) (2 * m / 2)).bind fun w =>
                  PMF.pure (J, w) := by
            simp only [P_A, PMF.map_bind]
            have hI : ∀ I : Fin N → Fin t → Fin (2 * m / 2),
                ((uniformOfFintype (Fin N → Fin t → Fin (2 * m / 2))).bind fun J =>
                  (uniformVecTupleInSubspacePMF A (2 * m / 2)).bind fun v =>
                    (uniformVecTupleInSubspacePMF (orthComplement A) (2 * m / 2)).bind fun w =>
                      (if hv : ∀ i, v i ∈ A then
                        if hw : ∀ j, w j ∈ orthComplement A then
                          PMF.pure (SimpleMSK.mk A hA v hv w hw I J)
                        else
                          PMF.pure (SimpleMSK.mk A hA (fun _ => 0) (fun _ => A.zero_mem)
                            (fun _ => 0) (fun _ => (orthComplement A).zero_mem) I J)
                      else
                        PMF.pure (SimpleMSK.mk A hA (fun _ => 0) (fun _ => A.zero_mem)
                          (fun _ => 0) (fun _ => (orthComplement A).zero_mem) I J)).map
                      fun msk : SimpleMSK N (2 * m) t => (msk.J, msk.w)) =
                (uniformOfFintype (Fin N → Fin t → Fin (2 * m / 2))).bind fun J =>
                  (uniformVecTupleInSubspacePMF (orthComplement A) (2 * m / 2)).bind fun w =>
                    PMF.pure (J, w) := by
              intro I
              refine bind_congr_on_support _ _ _ fun J _ => ?_
              have hv_const : ∀ v ∈ (uniformVecTupleInSubspacePMF A (2 * m / 2)).support,
                  ((uniformVecTupleInSubspacePMF (orthComplement A) (2 * m / 2)).bind fun w =>
                    (if hv' : ∀ i, v i ∈ A then
                      if hw : ∀ j, w j ∈ orthComplement A then
                        PMF.pure (SimpleMSK.mk A hA v hv' w hw I J)
                      else
                        PMF.pure (SimpleMSK.mk A hA (fun _ => 0) (fun _ => A.zero_mem)
                          (fun _ => 0) (fun _ => (orthComplement A).zero_mem) I J)
                    else
                      PMF.pure (SimpleMSK.mk A hA (fun _ => 0) (fun _ => A.zero_mem)
                        (fun _ => 0) (fun _ => (orthComplement A).zero_mem) I J)).map
                      fun msk : SimpleMSK N (2 * m) t => (msk.J, msk.w)) =
                  (uniformVecTupleInSubspacePMF (orthComplement A) (2 * m / 2)).bind fun w =>
                    PMF.pure (J, w) := by
                intro v hv_supp
                have hv : ∀ i, v i ∈ A := fun i => by
                  by_contra hni
                  apply (PMF.mem_support_iff _ _).mp hv_supp
                  rw [uniformVecTupleInSubspacePMF_apply]
                  exact Finset.prod_eq_zero (mem_univ i)
                    (by rw [uniformInSubspacePMF_apply]; simp [hni])
                refine bind_congr_on_support _ _ _ fun w hw_supp => ?_
                have hw : ∀ j, w j ∈ orthComplement A := fun j => by
                  by_contra hnj
                  apply (PMF.mem_support_iff _ _).mp hw_supp
                  rw [uniformVecTupleInSubspacePMF_apply]
                  exact Finset.prod_eq_zero (mem_univ j)
                    (by rw [uniformInSubspacePMF_apply]; simp [hnj])
                rw [dite_eq_left_of_eq_true (eq_true hv),
                  dite_eq_left_of_eq_true (eq_true hw), PMF.pure_map]
              rw [bind_congr_on_support _ _ _ hv_const, PMF.bind_const]
            rw [bind_congr_on_support _ _ _ fun I _ => hI I, PMF.bind_const]
          let EW : Set ((Fin N → Fin t → Fin (2 * m / 2)) × (Fin (2 * m / 2) → Vec (2 * m))) :=
            {p | let Jadv := (Finset.univ.filter (fun j : Fin N => N - C ≤ j.1)).biUnion
                   (fun j => Finset.univ.image (p.1 j))
                 let Jid := Finset.univ.image (p.1 id)
                 let Wadv := Submodule.span (ZMod 2) (p.2 '' (Jadv : Set (Fin (2 * m / 2))))
                 let Wid := Submodule.span (ZMod 2) (p.2 '' (Jid : Set (Fin (2 * m / 2))))
                 ¬ (4 * Module.finrank (ZMod 2) Wadv + t ≤
                   4 * Module.finrank (ZMod 2) ↥(Wadv ⊔ Wid))}
          have hpre := PMF.toOuterMeasure_map_apply (p := P_A)
            (fun msk : SimpleMSK N (2 * m) t => (msk.J, msk.w)) EW
          rw [hP_proj] at hpre
          have heq_set :
              {msk : SimpleMSK N (2 * m) t |
                ¬ (4 * Module.finrank (ZMod 2) (advSubspaceW C msk) + t ≤
                  4 * Module.finrank (ZMod 2) ↥(advSubspaceW C msk ⊔ userSubspaceW msk id))} =
              (fun msk : SimpleMSK N (2 * m) t => (msk.J, msk.w)) ⁻¹' EW := by
            ext msk
            simp only [EW, Set.mem_preimage, Set.mem_ofPred_eq]
            rw [advSubspaceW_eq, userSubspaceW_eq]
          rw [heq_set, ← hpre]
          exact hV_user (2 * m / 2) hhalf (orthComplement A) hAp id hid_lt
        calc P_A.toOuterMeasure {msk | ¬ IsGood C msk}
            ≤ (∑ id ∈ HUsers, ENNReal.ofReal pU) + (∑ id ∈ HUsers, ENNReal.ofReal pU) :=
              hstep_union.trans (add_le_add (sum_le_sum hV_marg) (sum_le_sum hW_marg))
          _ = ENNReal.ofReal (2 * ((N - C : ℕ) : ℝ) * pU) := by
              rw [sum_const, hcard_HU, nsmul_eq_mul, ← two_mul, ← mul_assoc,
                ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
                ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
    · have h0 : uniformSubspacePMF (2 * m) (2 * m / 2) (Nat.div_le_self _ 2) A = 0 :=
        (PMF.apply_eq_zero_iff _ _).mpr hA_supp
      rw [h0, zero_mul, zero_mul]
  calc ∑' A : SubspaceZ2 (2 * m), _
      ≤ ∑' A : SubspaceZ2 (2 * m),
          uniformSubspacePMF (2 * m) (2 * m / 2) (Nat.div_le_self _ 2) A *
            ((if t / 8 + 1 ≤ Module.finrank (ZMod 2) ↥(A ⊓ orthComplement A) then 1 else 0) +
              ENNReal.ofReal (2 * ((N - C : ℕ) : ℝ) * pU)) :=
        tsum_le_tsum hbound_A
    _ = (uniformSubspacePMF (2 * m) (2 * m / 2) (Nat.div_le_self _ 2)).toOuterMeasure
          {A : SubspaceZ2 (2 * m) |
            t / 8 + 1 ≤ Module.finrank (ZMod 2) ↥(A ⊓ orthComplement A)} +
        ENNReal.ofReal (2 * ((N - C : ℕ) : ℝ) * pU) := by
        simp_rw [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        congr 1
        rw [PMF.toOuterMeasure_apply]
        refine tsum_congr fun A => ?_
        by_cases h : t / 8 + 1 ≤ Module.finrank (ZMod 2) ↥(A ⊓ orthComplement A) <;>
          simp only [Set.indicator, Set.mem_ofPred_eq, h, ↓reduceIte, mul_one, mul_zero]
    _ ≤ ENNReal.ofReal pIso + ENNReal.ofReal (2 * ((N - C : ℕ) : ℝ) * pU) := by
        gcongr
        rw [ENNReal.le_ofReal_iff_toReal_le (toOuterMeasure_ne_top _ _) (by positivity)]
        have hpmf_eq : uniformSubspacePMF (2 * m) (2 * m / 2) (Nat.div_le_self _ 2) =
            uniformSubspacePMF (2 * m) m (by omega) := by
          ext A; simp only [uniformSubspacePMF_apply, hhalf]
        rw [hpmf_eq]
        exact prob_isotropic_intersection_ge m (t / 8 + 1)
    _ = ENNReal.ofReal (2 * ((N - C : ℕ) : ℝ) * pU + pIso) := by
        rw [add_comm, ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-! ### Asymptotic parameter family and Lemma `good` (negligible failure probability) -/

/-- Asymptotic parameter family `(N, m, t, C)` for the Simple FQM construction (Section 4,
`main.tex:344-358`), with subspace ambient dimension `n(λ) = 2 * m(λ)` and `t(λ) ≥ λ`,
`2 * C(λ) * t(λ) ≤ m(λ)`, `8 * t(λ) ≤ m(λ)`, and polynomially bounded user count `N(λ)`. -/
structure SimpleParams where
  /-- Total number of users `N(λ)`. -/
  N : ℕ → ℕ
  /-- Collusion bound `C(λ)`. -/
  C : ℕ → ℕ
  /-- Half of the ambient dimension `m(λ) = n(λ) / 2`. -/
  m : ℕ → ℕ
  /-- Number of basis-pool samples `t(λ)` per user. -/
  t : ℕ → ℕ
  /-- User count is polynomially bounded in `λ`. -/
  N_poly : Cslib.PolynomiallyBounded N
  /-- Collusion bound is strictly below the user count (at least one honest user). -/
  C_lt_N : ∀ l, C l < N l
  /-- Positive half-dimension. -/
  m_pos : ∀ l, 0 < m l
  /-- `C(λ) * t(λ) ≤ m(λ) / 2 = n(λ) / 4`. -/
  hCt : ∀ l, 2 * (C l * t l) ≤ m l
  /-- `8 * t(λ) ≤ m(λ)`. -/
  ht : ∀ l, 8 * t l ≤ m l
  /-- Linear security growth `t(λ) ≥ λ` (giving `2^{-Ω(t)} = negl(λ)`). -/
  ht_ge : ∀ l, l ≤ t l
  /-- Half-dimension is polynomially bounded in `λ`. -/
  m_poly : Cslib.PolynomiallyBounded m

/-- **Lemma `thm:good` (asymptotic form, `main.tex:778-780`)**:
under any `SimpleParams`, the probability that `msk ← simpleSetupPMF` fails to satisfy `IsGood`
is negligible in the security parameter `λ`. -/
theorem lemma_good_overwhelming (P : SimpleParams) :
    Negligible (fun l =>
      Real.toNNReal (((simpleSetupPMF (P.N l) (2 * P.m l) (P.t l) (by
        have := P.m_pos l; omega)).toOuterMeasure
        {msk : SimpleMSK (P.N l) (2 * P.m l) (P.t l) | ¬ IsGood (P.C l) msk}).toReal)) := by
  -- Compare each term of `lemma_good_prob_bound` against geometric decay in `l / 8`
  have hgeom1 : Negligible (fun l : ℕ => ((125 / 144 : ℝ≥0)) ^ (l / 4)) :=
    (negligible_geometric (ratio := (125 / 144 : ℝ≥0)) (by norm_num)).div_const (by omega)
  have hgeom2 : Negligible (fun l : ℕ => ((2 : ℝ≥0)⁻¹) ^ (l / 4)) :=
    (negligible_geometric (ratio := (2 : ℝ≥0)⁻¹) (by norm_num)).div_const (by omega)
  have hgeom3 : Negligible (fun l : ℕ => ((2 : ℝ≥0)⁻¹) ^ (l / 8)) :=
    (negligible_geometric (ratio := (2 : ℝ≥0)⁻¹) (by norm_num)).div_const (by omega)
  have hp1 : Cslib.PolynomiallyBounded (fun l => 2 * P.N l) :=
    Cslib.PolynomiallyBounded.mul (Cslib.PolynomiallyBounded.const 2) P.N_poly
  have hp2 : Cslib.PolynomiallyBounded (fun l => 4 * P.N l * (P.m l + 1)) := by
    have hm1 : Cslib.PolynomiallyBounded (fun l => P.m l + 1) :=
      Cslib.PolynomiallyBounded.add P.m_poly (Cslib.PolynomiallyBounded.const 1)
    exact Cslib.PolynomiallyBounded.mul
      (Cslib.PolynomiallyBounded.mul (Cslib.PolynomiallyBounded.const 4) P.N_poly) hm1
  have hp3 : Cslib.PolynomiallyBounded (fun _ : ℕ => 64) :=
    Cslib.PolynomiallyBounded.const 64
  have hdom : Negligible (fun l =>
      ((2 * P.N l : ℕ) : ℝ≥0) * ((125 / 144 : ℝ≥0)) ^ (l / 4) +
      ((4 * P.N l * (P.m l + 1) : ℕ) : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ (l / 4) +
      ((64 : ℕ) : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ (l / 8)) :=
    ((hgeom1.polynomiallyBounded_mul hp1).add
      (hgeom2.polynomiallyBounded_mul hp2)).add
      (hgeom3.polynomiallyBounded_mul hp3)
  refine negligible_of_eventually_le hdom ?_
  rw [Filter.EventuallyLE, Filter.eventually_atTop]
  refine ⟨16, fun l hl => ?_⟩
  rw [Real.toNNReal_le_iff_le_coe]
  have hq := lemma_good_prob_bound (N := P.N l) (C := P.C l)
    (P.m_pos l) (P.hCt l) (P.ht l)
  refine hq.trans ?_
  have ht_ge : l ≤ P.t l := P.ht_ge l
  have hm_ge : 8 * P.t l ≤ P.m l := P.ht l
  have hCt_le : 2 * (P.C l * P.t l) ≤ P.m l := P.hCt l
  -- Term 1: `(125/144)^(t/4) ≤ (125/144)^(l/4)`
  have hterm1 : (125 / 144 : ℝ) ^ (P.t l / 4) ≤ (125 / 144 : ℝ) ^ (l / 4) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.div_le_div_right ht_ge)
  -- Term 2: `((t+3)/4) * 2^(C*t + (t+3)/4) / 2^m ≤ 2 * (m + 1) * (1/2)^(l/4)`
  have hterm2 : (((P.t l + 3) / 4 : ℕ) : ℝ) *
      (2 : ℝ) ^ (P.C l * P.t l + (P.t l + 3) / 4) / (2 : ℝ) ^ (P.m l) ≤
      2 * ((P.m l + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (l / 4) := by
    have hexp_le : P.C l * P.t l + (P.t l + 3) / 4 + l / 4 ≤ P.m l := by omega
    have hpow : (2 : ℝ) ^ (P.C l * P.t l + (P.t l + 3) / 4) / (2 : ℝ) ^ (P.m l) ≤
        (2 : ℝ)⁻¹ ^ (l / 4) := by
      rw [inv_pow, div_le_iff₀ (by positivity)]
      have hmul : (2 : ℝ) ^ (P.C l * P.t l + (P.t l + 3) / 4) * (2 : ℝ) ^ (l / 4) ≤
          (2 : ℝ) ^ (P.m l) := by
        rw [← pow_add]
        exact pow_le_pow_right₀ (by norm_num) hexp_le
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (l / 4) := by positivity
      calc (2 : ℝ) ^ (P.C l * P.t l + (P.t l + 3) / 4)
          = ((2 : ℝ) ^ (P.C l * P.t l + (P.t l + 3) / 4) * (2 : ℝ) ^ (l / 4)) *
              ((2 : ℝ) ^ (l / 4))⁻¹ := by field_simp
        _ ≤ (2 : ℝ) ^ (P.m l) * ((2 : ℝ) ^ (l / 4))⁻¹ :=
            mul_le_mul_of_nonneg_right hmul (by positivity)
        _ = ((2 : ℝ) ^ (l / 4))⁻¹ * (2 : ℝ) ^ (P.m l) := mul_comm _ _
    have hcoeff : (((P.t l + 3) / 4 : ℕ) : ℝ) ≤ 2 * ((P.m l + 1 : ℕ) : ℝ) := by
      have : (P.t l + 3) / 4 ≤ 2 * (P.m l + 1) := by omega
      exact_mod_cast this
    calc (((P.t l + 3) / 4 : ℕ) : ℝ) *
          (2 : ℝ) ^ (P.C l * P.t l + (P.t l + 3) / 4) / (2 : ℝ) ^ (P.m l)
        = (((P.t l + 3) / 4 : ℕ) : ℝ) *
          ((2 : ℝ) ^ (P.C l * P.t l + (P.t l + 3) / 4) / (2 : ℝ) ^ (P.m l)) := by ring
      _ ≤ (2 * ((P.m l + 1 : ℕ) : ℝ)) * (2 : ℝ)⁻¹ ^ (l / 4) :=
          mul_le_mul hcoeff hpow (by positivity) (by positivity)
  -- Term 3: `(t/8 + 1) * (t/8) / 2 ≥ l / 8` when `l ≥ 16` (so `t / 8 ≥ 2`)
  have hterm3 : (2 : ℝ)⁻¹ ^ ((P.t l / 8 + 1) * (P.t l / 8) / 2) ≤ (2 : ℝ)⁻¹ ^ (l / 8) := by
    have hq8 : 2 ≤ P.t l / 8 := by omega
    have hquad : l / 8 ≤ (P.t l / 8 + 1) * (P.t l / 8) / 2 := by
      have h1 : 2 * (P.t l / 8) ≤ (P.t l / 8 + 1) * (P.t l / 8) :=
        Nat.mul_le_mul_right (P.t l / 8) (by omega)
      omega
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hquad
  have hNC : ((P.N l - P.C l : ℕ) : ℝ) ≤ (P.N l : ℝ) := by
    exact_mod_cast Nat.sub_le (P.N l) (P.C l)
  push_cast
  have h1 : 2 * ((P.N l - P.C l : ℕ) : ℝ) * (125 / 144 : ℝ) ^ (P.t l / 4) ≤
      2 * (P.N l : ℝ) * (125 / 144 : ℝ) ^ (l / 4) :=
    mul_le_mul (by linarith) hterm1 (by positivity) (by positivity)
  have h2 : 2 * ((P.N l - P.C l : ℕ) : ℝ) *
      ((((P.t l + 3) / 4 : ℕ) : ℝ) *
        (2 : ℝ) ^ (P.C l * P.t l + (P.t l + 3) / 4) / (2 : ℝ) ^ (P.m l)) ≤
      4 * (P.N l : ℝ) * ((P.m l : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (l / 4) := by
    calc 2 * ((P.N l - P.C l : ℕ) : ℝ) *
          ((((P.t l + 3) / 4 : ℕ) : ℝ) *
            (2 : ℝ) ^ (P.C l * P.t l + (P.t l + 3) / 4) / (2 : ℝ) ^ (P.m l))
        ≤ 2 * (P.N l : ℝ) * (2 * ((P.m l + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (l / 4)) :=
          mul_le_mul (by linarith) hterm2 (by positivity) (by positivity)
      _ = 4 * (P.N l : ℝ) * ((P.m l : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (l / 4) := by
          push_cast; ring
  have h3 : 64 * (2 : ℝ)⁻¹ ^ ((P.t l / 8 + 1) * (P.t l / 8) / 2) ≤
      64 * (2 : ℝ)⁻¹ ^ (l / 8) :=
    mul_le_mul_of_nonneg_left hterm3 (by norm_num)
  linarith

end Papers.arxiv_2110_09733
