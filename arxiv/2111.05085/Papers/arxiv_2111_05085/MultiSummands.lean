module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Heintze, "$ S $-unit values of $
   G_n + G_m $ in function fields", arXiv:2111.05085 (v1), https://arxiv.org/abs/2111.05085v1,
   DOI: https://doi.org/10.5486/PMD.2023.9439. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05085.OneSummand

/-!
# Generalized Multi-Summand Bound (Remark 3) and `RatFunc ℂ` Witnesses

Formalizes Remark 3 (`\label{eq:generalized}`) of Sebastian Heintze,
*"$S$-unit values of $G_n + G_m$ in function fields"*, `arXiv:2111.05085v1`
(*Publ. Math. Debrecen* 102 (2023), 429–437), together with concrete joint non-vacuity and
hypothesis-sharpness witnesses on `RatFunc ℂ`, entirely under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2111_05085.exists_bound_polyTwisted_add_const_sum_mem_sUnitSet`: inductive
  $t$-summand finiteness bound for polynomial-twisted Binet sums with an additive constant shift
  $c \in F$, capturing the merged coefficients $A_q(X) + A_0(X) X^b \in \mathbb{N}[X] \setminus
  \{0\}$ when reducing identical characteristic roots across summands.
- `Papers.arxiv_2111_05085.exists_bound_sum_mem_sUnitSet` and
  `Papers.arxiv_2111_05085.exists_bound_sup_le_of_sum_mem_sUnitSet`: **Remark 3**
  (`\label{eq:generalized}`), showing that under the hypotheses of Theorem 2,
  $G_{n_1} + \cdots + G_{n_t} \in \mathcal{O}_S^*$ with $n_1 > \cdots > n_t$ implies
  $\max_i n_i \le C$ for an effectively computable constant $C$.
- `Papers.arxiv_2111_05085.joint_nonvacuity_ratFunc_complex`: joint non-vacuity witness
  $G_n = X^n + (X - 1)^n$ on `RatFunc ℂ` satisfying all hypotheses of Theorems 1, 2, and Remark 3
  simultaneously with $G_0, G_1 + G_0, G_2 + G_1 + G_0 \in \mathcal{O}_S^*$.
- `Papers.arxiv_2111_05085.nondegeneracy_sharpness_ratFunc_complex`: sharpness witness
  $G_n = X^n + (2X)^n$ on `RatFunc ℂ` showing that without non-degeneracy,
  $G_n \in \mathcal{O}_S^*$ for all $n \in \mathbb{N}$.
- `Papers.arxiv_2111_05085.mulIndep_sharpness_ratFunc_complex`: sharpness witness
  $\gamma = X, \delta = X^2$ on `RatFunc ℂ` showing that Lemma 6 fails without multiplicative
  independence.

## Source correspondence

- `main.tex`, Section 2, Remark 3 (`\label{eq:generalized}`,
  ll. 173–187): inductive $t$-summand generalization
  $G_{n_1} + \cdots + G_{n_t} \in \mathcal{O}_S^*$ with $n_1 > \cdots > n_t$.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped Polynomial

namespace Papers.arxiv_2111_05085

open TauCeti

/-! ### 1. Inductive helper lemmas and Remark 3 (`\label{eq:generalized}`) -/

section MultiSummands

private theorem exists_nat_bound_forall_mem {α : Type*} (s : Finset α) (P : α → ℕ → Prop)
    (hmono : ∀ a C₁ C₂, C₁ ≤ C₂ → P a C₁ → P a C₂) (hex : ∀ a ∈ s, ∃ C, P a C) :
    ∃ C, ∀ a ∈ s, P a C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨C₁, hC₁⟩ := hex a (Finset.mem_insert_self a s)
    obtain ⟨C₂, hC₂⟩ := ih fun b hb ↦ hex b (Finset.mem_insert_of_mem hb)
    exact ⟨max C₁ C₂, fun b hb ↦ by
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact hmono _ _ _ (le_max_left _ _) hC₁
      · exact hmono _ _ _ (le_max_right _ _) (hC₂ b hb')⟩

private theorem map_nat_poly_ne_zero {k : Type*} [Field k] [CharZero k] {A : ℕ[X]}
    (hA : A ≠ 0) :
    Polynomial.map (algebraMap ℕ k) A ≠ 0 := by
  intro hmap
  apply hA
  ext m
  have hc := congrArg (fun p : k[X] ↦ p.coeff m) hmap
  rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
  change ((A.coeff m : ℕ) : k) = 0 at hc
  exact Nat.cast_eq_zero.mp hc

private theorem nat_poly_add_mul_pow_ne_zero {A B : ℕ[X]} (hA : A ≠ 0) (b : ℕ) :
    A + B * Polynomial.X ^ b ≠ 0 := by
  intro hsum
  apply hA
  ext m
  have hc := congrArg (fun p : ℕ[X] ↦ p.coeff m) hsum
  rw [Polynomial.coeff_add, Polynomial.coeff_zero] at hc
  exact Nat.eq_zero_of_add_eq_zero_right hc

private theorem one_le_globalHeight_of_notMem_range {k F : Type*} [Field k] [Field F]
    [Algebra k F] [IsAlgClosed k] (hF : IsFunctionField k F) {u : Fˣ}
    (hu : (u : F) ∉ Set.range (algebraMap k F)) :
    1 ≤ Divisor.globalHeight hF u := by
  have hne : Divisor.globalHeight hF u ≠ 0 := by
    rw [ne_eq, Divisor.globalHeight_eq_zero_iff_mem_range_algebraMap hF
      (isIntegrallyClosedIn_of_isAlgClosed (k := k) (A := F))]
    exact hu
  omega

/-- Inductive polynomial-twisted $t$-summand $S$-unit bound with an additive constant shift:
if `G` is a non-degenerate simple linear recurrence of order `d ≥ 2` over a function field `F / k`
(`k` algebraically closed of characteristic zero) whose roots are non-constant and pairwise
multiplicatively independent modulo `k`, and `A : Fin t → ℕ[X]` consists of nonzero polynomials,
then for any `c : F` and finite place set `S`, there exists `C : ℕ` such that every strictly
decreasing tuple `n : Fin t → ℕ` with `(∑ p, ∑ i, f_i A_p(α_i) α_i^(n_p)) + c ∈ sUnitSet S`
satisfies `n p ≤ C` for all `p : Fin t`. -/
theorem exists_bound_polyTwisted_add_const_sum_mem_sUnitSet {k F : Type*} [Field k] [Field F]
    [Algebra k F] [CharZero k] [IsAlgClosed k] (hF : IsFunctionField k F)
    (S : Finset (Place k F)) {d : ℕ} {G : SimpleLinearRecurrence F d}
    (hd : 2 ≤ d) (hnondeg : G.IsNondegenerate k)
    (hroots : ∀ i : Fin d, G.root i ∉ Set.range (algebraMap k F))
    (hindep : ∀ i j : Fin d, i ≠ j → AreMulIndepModConstants k (G.root i) (G.root j))
    (t : ℕ) (c : F) (A : Fin t → ℕ[X]) (hA : ∀ p : Fin t, A p ≠ 0) :
    ∃ C : ℕ, ∀ n : Fin t → ℕ, StrictAnti n →
      (∑ p : Fin t, ∑ i : Fin d,
        (G.coeff i * Polynomial.aeval (G.root i) (Polynomial.map (algebraMap ℕ k) (A p))) *
          G.root i ^ n p) + c ∈ sUnitSet S →
      ∀ p : Fin t, n p ≤ C := by
  classical
  induction t generalizing c with
  | zero =>
    exact ⟨0, fun n _ _ p ↦ p.elim0⟩
  | succ t ih =>
    let u : Fin (t + 1) → Fin d → F := fun p i ↦
      G.coeff i * Polynomial.aeval (G.root i) (Polynomial.map (algebraMap ℕ k) (A p))
    have hu_ne : ∀ p : Fin (t + 1), ∀ i : Fin d, u p i ≠ 0 := fun p i ↦ by
      have hAp : Polynomial.map (algebraMap ℕ k) (A p) ≠ 0 := map_nat_poly_ne_zero (hA p)
      have hru : (G.rootUnit i : F) ∉ Set.range (algebraMap k F) := by
        simpa using hroots i
      obtain ⟨hAu, _⟩ := height_aeval_of_notMem_range hF hru hAp
      exact mul_ne_zero (G.coeff_ne_zero i) (by simpa using hAu)
    let uUnit : Fin (t + 1) → Fin d → Fˣ := fun p i ↦ Units.mk0 (u p i) (hu_ne p i)
    let cUnit : Fˣ := if hc : c = 0 then 1 else Units.mk0 c hc
    let fam : (Fin (t + 1) × Fin d) ⊕ Fin d ⊕ Unit → Fˣ :=
      Sum.elim (fun x ↦ uUnit x.1 x.2) (Sum.elim G.rootUnit (fun _ ↦ cUnit))
    let S₀ : Finset (Place k F) := enlargePlacesByUnits hF S fam
    have hSsub : S ⊆ S₀ := subset_enlargePlacesByUnits hF S fam
    have huS₀ : ∀ p i, uUnit p i ∈ Place.sUnits S₀ := fun p i ↦
      mem_sUnits_enlargePlacesByUnits hF S fam (Sum.inl (p, i))
    have hrootS₀ : ∀ i, G.rootUnit i ∈ Place.sUnits S₀ := fun i ↦
      mem_sUnits_enlargePlacesByUnits hF S fam (Sum.inr (Sum.inl i))
    have hcS₀ : cUnit ∈ Place.sUnits S₀ :=
      mem_sUnits_enlargePlacesByUnits hF S fam (Sum.inr (Sum.inr ()))
    let B₁ : ℕ := brownawellMasserBound S₀ ((t + 1) * d + 1)
    let C_same : ℕ := B₁ + Finset.univ.sup fun x : Fin (t + 1) × Fin d × Fin d ↦
      Divisor.globalHeight hF (uUnit x.1 x.2.2 / uUnit x.1 x.2.1)
    let C_const : ℕ := B₁ + Finset.univ.sup fun x : Fin (t + 1) × Fin d ↦
      Divisor.globalHeight hF (cUnit / uUnit x.1 x.2)
    let C_bound : ℕ := max C_same C_const
    let C_diff : ℕ := B₁ + Finset.univ.sup fun x : Fin (t + 1) × Fin d ↦
      Divisor.globalHeight hF (uUnit x.1 x.2 / uUnit 0 x.2)
    let C_indep : ℕ := Finset.univ.sup fun x : Fin (t + 1) × Fin d × Fin d ↦
      quotOfIndepBound hF (G.rootUnit x.2.1) (G.rootUnit x.2.2)
        (B₁ + Divisor.globalHeight hF (uUnit x.1 x.2.2 / uUnit 0 x.2.1))
    let s_elim : Finset (Fin (t + 1) × ℕ) :=
      (Finset.univ.filter fun p : Fin (t + 1) ↦ p ≠ 0) ×ˢ Finset.range (C_bound + 1)
    have hex_elim : ∃ C_elim : ℕ, ∀ pv ∈ s_elim,
        ∀ n' : Fin t → ℕ, StrictAnti n' →
          (∑ r : Fin t, ∑ i : Fin d,
            (G.coeff i * Polynomial.aeval (G.root i)
              (Polynomial.map (algebraMap ℕ k) (A (pv.1.succAbove r)))) *
              G.root i ^ n' r) +
            (c + ∑ i : Fin d, u pv.1 i * G.root i ^ pv.2) ∈ sUnitSet S →
          ∀ r : Fin t, n' r ≤ C_elim := by
      refine exists_nat_bound_forall_mem s_elim _
        (fun _ _ _ hle h n' hn' hs' r ↦ (h n' hn' hs' r).trans hle) fun pv _ ↦ ?_
      exact ih (c + ∑ i : Fin d, u pv.1 i * G.root i ^ pv.2)
        (fun r ↦ A (pv.1.succAbove r)) (fun r ↦ hA _)
    obtain ⟨C_elim, hC_elim⟩ := hex_elim
    let mergeA (q' : Fin t) (b : ℕ) : Fin t → ℕ[X] :=
      Function.update (fun r : Fin t ↦ A r.succ) q' (A q'.succ + A 0 * Polynomial.X ^ b)
    have hmergeA : ∀ q' b r, mergeA q' b r ≠ 0 := fun q' b r ↦ by
      by_cases hr : r = q'
      · rw [hr]
        simp only [mergeA, Function.update_self]
        exact nat_poly_add_mul_pow_ne_zero (hA q'.succ) b
      · simp only [mergeA, Function.update_of_ne hr]
        exact hA r.succ
    let s_merge : Finset (Fin t × ℕ) := Finset.univ ×ˢ Finset.Icc 1 C_diff
    have hex_merge : ∃ C_merge : ℕ, ∀ qb ∈ s_merge,
        ∀ n' : Fin t → ℕ, StrictAnti n' →
          (∑ r : Fin t, ∑ i : Fin d,
            (G.coeff i * Polynomial.aeval (G.root i)
              (Polynomial.map (algebraMap ℕ k) (mergeA qb.1 qb.2 r))) *
              G.root i ^ n' r) + c ∈ sUnitSet S →
          ∀ r : Fin t, n' r ≤ C_merge := by
      refine exists_nat_bound_forall_mem s_merge _
        (fun _ _ _ hle h n' hn' hs' r ↦ (h n' hn' hs' r).trans hle) fun qb _ ↦ ?_
      exact ih c (mergeA qb.1 qb.2) (hmergeA qb.1 qb.2)
    obtain ⟨C_merge, hC_merge⟩ := hex_merge
    refine ⟨max C_bound (max C_elim (max C_indep (C_merge + C_diff))), fun n hn_anti hmem p ↦ ?_⟩
    suffices h0 : n 0 ≤ max C_bound (max C_elim (max C_indep (C_merge + C_diff))) by
      exact (hn_anti.antitone (Fin.zero_le p)).trans h0
    let s : Fˣ := Units.mk0 _ (ne_zero_of_mem_sUnitSet hmem)
    have hsS₀ : s ∈ Place.sUnits S₀ :=
      (Place.sUnits_mono hSsub) (unitsMk0_mem_sUnits_of_mem_sUnitSet hmem)
    let T : (Fin (t + 1) × Fin d) ⊕ Bool → Fˣ :=
      Sum.elim (fun x ↦ uUnit x.1 x.2 * G.rootUnit x.2 ^ n x.1)
        (fun b ↦ if b then cUnit else -s)
    let I : Finset ((Fin (t + 1) × Fin d) ⊕ Bool) := Finset.univ.filter fun x ↦
      match x with
      | Sum.inl _ => true
      | Sum.inr false => true
      | Sum.inr true => c ≠ 0
    have hTS₀ : ∀ x ∈ I, T x ∈ Place.sUnits S₀ := fun x _ ↦ by
      cases x with
      | inl pi =>
        exact mul_mem (huS₀ pi.1 pi.2) (pow_mem (hrootS₀ pi.2) (n pi.1))
      | inr b =>
        cases b
        · exact Place.neg_units_mem_sUnits.mpr hsS₀
        · exact hcS₀
    have hsum_I : ∑ x ∈ I, (T x : F) = 0 := by
      have hsplit : I = (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩) ∪
          (if c = 0 then {Sum.inr false} else {Sum.inr false, Sum.inr true}) := by
        ext x
        rcases x with ⟨p, i⟩ | b
        · simp [I]
        · cases b
          · split_ifs <;> simp [I]
          · split_ifs with hc <;> simp [I, hc]
      rw [hsplit, Finset.sum_union]
      · rw [Finset.sum_map, Fintype.sum_prod_type]
        dsimp only [Function.Embedding.coeFn_mk]
        have hT_inl : ∑ p : Fin (t + 1), ∑ i : Fin d, (T (Sum.inl (p, i)) : F) =
            ∑ p : Fin (t + 1), ∑ i : Fin d, u p i * G.root i ^ n p := by
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          simp [T, uUnit]
        rw [hT_inl]
        have hs_val : (s : F) = (∑ p : Fin (t + 1), ∑ i : Fin d, u p i * G.root i ^ n p) + c :=
          Units.val_mk0 _
        split_ifs with hc
        · rw [Finset.sum_singleton]
          change (∑ p : Fin (t + 1), ∑ i : Fin d, u p i * G.root i ^ n p) + -(s : F) = 0
          rw [hs_val, hc]
          ring
        · have hne_pair : (Sum.inr false : (Fin (t + 1) × Fin d) ⊕ Bool) ≠ Sum.inr true := by
            simp
          rw [Finset.sum_pair hne_pair]
          have hcU : (cUnit : F) = c := by simp [cUnit, hc]
          change (∑ p : Fin (t + 1), ∑ i : Fin d, u p i * G.root i ^ n p) +
              (-(s : F) + (cUnit : F)) = 0
          rw [hs_val, hcU]
          ring
      · rw [Finset.disjoint_left]
        intro x hx
        rcases Finset.mem_map.mp hx with ⟨pi, _, rfl⟩
        split_ifs <;> simp
    obtain ⟨P, hPmin, hPdisj, hPsub, hPcov⟩ :=
      exists_partition_minimalVanishingSubsum (t := fun x ↦ (T x : F)) I hsum_I
    have hBM : ∀ M ∈ P, ∀ a ∈ M, ∀ b ∈ M, Divisor.globalHeight hF (T a / T b) ≤ B₁ := by
      intro M hMP a ha b hb
      have hMle : M.card - 1 ≤ (t + 1) * d + 1 := by
        have hcard : M.card ≤ Fintype.card ((Fin (t + 1) × Fin d) ⊕ Bool) :=
          Finset.card_le_univ M
        simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_bool] at hcard
        omega
      have hdiv := globalHeight_div_le_of_minimalVanishingSubsum hF S₀
        (fun x hx ↦ hTS₀ x (hPsub M hMP hx)) (hPmin M hMP) ha hb
      exact hdiv.trans (brownawellMasserBound_mono S₀ hMle)
    have hbound_of_exists_le : (∃ q : Fin (t + 1), n q ≤ C_bound) →
        n 0 ≤ max C_bound (max C_elim (max C_indep (C_merge + C_diff))) := by
      rintro ⟨q, hq⟩
      rcases eq_or_ne q 0 with rfl | hq0
      · exact hq.trans (le_max_left _ _)
      · have hmem_elim : (q, n q) ∈ s_elim :=
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq0⟩,
            Finset.mem_range.mpr (Nat.lt_succ_of_le hq)⟩
        have htpos : 0 < t := by
          have hq_lt : (q : ℕ) < t + 1 := q.isLt
          have hq_pos : 0 < (q : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ hq0 (Fin.ext h0)
          omega
        let n' : Fin t → ℕ := fun r ↦ n (q.succAbove r)
        have hn'_anti : StrictAnti n' := fun r₁ r₂ hr ↦ hn_anti (Fin.strictMono_succAbove q hr)
        have hsum'_mem : (∑ r : Fin t, ∑ i : Fin d,
            (G.coeff i * Polynomial.aeval (G.root i)
              (Polynomial.map (algebraMap ℕ k) (A (q.succAbove r)))) *
              G.root i ^ n' r) +
            (c + ∑ i : Fin d, u q i * G.root i ^ n q) ∈ sUnitSet S := by
          let g : Fin (t + 1) → F := fun r ↦ ∑ i : Fin d, u r i * G.root i ^ n r
          have hsplit := Fin.sum_univ_succAbove g q
          have heq : (∑ r : Fin t, ∑ i : Fin d,
              (G.coeff i * Polynomial.aeval (G.root i)
                (Polynomial.map (algebraMap ℕ k) (A (q.succAbove r)))) *
                G.root i ^ n' r) +
              (c + ∑ i : Fin d, u q i * G.root i ^ n q) =
              (∑ r : Fin (t + 1), g r) + c := by
            dsimp only [g, u, n'] at hsplit ⊢
            rw [hsplit]
            ring
          rw [heq]
          exact hmem
        let z : Fin t := ⟨0, htpos⟩
        have hqz : q.succAbove z = 0 := by
          have hzlt : z.castSucc < q := by
            change (0 : ℕ) < (q : ℕ)
            exact Nat.pos_of_ne_zero fun h0 ↦ hq0 (Fin.ext h0)
          rw [Fin.succAbove_of_castSucc_lt q z hzlt]
          rfl
        have hle := hC_elim (q, n q) hmem_elim n' hn'_anti hsum'_mem z
        change n (q.succAbove z) ≤ C_elim at hle
        rw [hqz] at hle
        exact hle.trans ((le_max_left _ _).trans (le_max_right _ _))
    by_cases hcaseA : ∃ M ∈ P, ∃ (q : Fin (t + 1)) (i j : Fin d),
        i ≠ j ∧ Sum.inl (q, i) ∈ M ∧ Sum.inl (q, j) ∈ M
    · obtain ⟨M, hMP, q, i, j, hij, hiM, hjM⟩ := hcaseA
      have hH := hBM M hMP _ hiM _ hjM
      have hpow : (G.rootUnit i / G.rootUnit j) ^ n q =
          (T (Sum.inl (q, i)) / T (Sum.inl (q, j))) * (uUnit q j / uUnit q i) := by
        apply Units.ext
        simp only [T, Sum.elim_inl, Units.val_pow_eq_pow_val, Units.val_mul,
          Units.val_div_eq_div_val, div_pow]
        have hui : (uUnit q i : F) ≠ 0 := (uUnit q i).ne_zero
        have huj : (uUnit q j : F) ≠ 0 := (uUnit q j).ne_zero
        have hai : (G.rootUnit i : F) ≠ 0 := (G.rootUnit i).ne_zero
        have haj : (G.rootUnit j : F) ≠ 0 := (G.rootUnit j).ne_zero
        field_simp [hui, huj, hai, haj]
      have hmul : n q * Divisor.globalHeight hF (G.rootUnit i / G.rootUnit j) ≤ C_same := by
        calc n q * Divisor.globalHeight hF (G.rootUnit i / G.rootUnit j)
            = Divisor.globalHeight hF ((G.rootUnit i / G.rootUnit j) ^ n q) :=
                (Divisor.globalHeight_pow hF _ _).symm
          _ = Divisor.globalHeight hF
                ((T (Sum.inl (q, i)) / T (Sum.inl (q, j))) * (uUnit q j / uUnit q i)) := by
                rw [hpow]
          _ ≤ Divisor.globalHeight hF (T (Sum.inl (q, i)) / T (Sum.inl (q, j))) +
                Divisor.globalHeight hF (uUnit q j / uUnit q i) :=
                Divisor.globalHeight_mul_le hF _ _
          _ ≤ C_same := Nat.add_le_add hH (Finset.le_sup
                (f := fun x : Fin (t + 1) × Fin d × Fin d ↦
                  Divisor.globalHeight hF (uUnit x.1 x.2.2 / uUnit x.1 x.2.1))
                (Finset.mem_univ (q, i, j)))
      have h1 : 1 ≤ Divisor.globalHeight hF (G.rootUnit i / G.rootUnit j) :=
        hnondeg.one_le_globalHeight_div hF
          (isIntegrallyClosedIn_of_isAlgClosed (k := k) (A := F)) hij
      have hnq : n q ≤ C_same := by nlinarith
      exact hbound_of_exists_le ⟨q, hnq.trans (le_max_left _ _)⟩
    · by_cases hcaseB : ∃ M ∈ P, ∃ (q : Fin (t + 1)) (i : Fin d),
          Sum.inl (q, i) ∈ M ∧ Sum.inr true ∈ M
      · obtain ⟨M, hMP, q, i, hiM, hcM⟩ := hcaseB
        have hH := hBM M hMP _ hiM _ hcM
        have hc_eq : T (Sum.inr true) = cUnit := by simp [T]
        have hpow : G.rootUnit i ^ n q =
            (T (Sum.inl (q, i)) / T (Sum.inr true)) * (cUnit / uUnit q i) := by
          apply Units.ext
          rw [hc_eq]
          simp only [T, Sum.elim_inl, Units.val_pow_eq_pow_val, Units.val_mul,
            Units.val_div_eq_div_val]
          have hui : (uUnit q i : F) ≠ 0 := (uUnit q i).ne_zero
          have hcu : (cUnit : F) ≠ 0 := cUnit.ne_zero
          field_simp [hui, hcu]
        have hmul : n q * Divisor.globalHeight hF (G.rootUnit i) ≤ C_const := by
          calc n q * Divisor.globalHeight hF (G.rootUnit i)
              = Divisor.globalHeight hF (G.rootUnit i ^ n q) :=
                  (Divisor.globalHeight_pow hF _ _).symm
            _ = Divisor.globalHeight hF
                  ((T (Sum.inl (q, i)) / T (Sum.inr true)) * (cUnit / uUnit q i)) := by
                  rw [hpow]
            _ ≤ Divisor.globalHeight hF (T (Sum.inl (q, i)) / T (Sum.inr true)) +
                  Divisor.globalHeight hF (cUnit / uUnit q i) :=
                  Divisor.globalHeight_mul_le hF _ _
            _ ≤ C_const := Nat.add_le_add hH (Finset.le_sup
                  (f := fun x : Fin (t + 1) × Fin d ↦
                    Divisor.globalHeight hF (cUnit / uUnit x.1 x.2))
                  (Finset.mem_univ (q, i)))
        have h1 : 1 ≤ Divisor.globalHeight hF (G.rootUnit i) :=
          one_le_globalHeight_of_notMem_range hF (by simpa using hroots i)
        have hnq : n q ≤ C_const := by nlinarith
        exact hbound_of_exists_le ⟨q, hnq.trans (le_max_right _ _)⟩
      · let i₀ : Fin d := ⟨0, by omega⟩
        let i₁ : Fin d := ⟨1, by omega⟩
        have hi01 : i₀ ≠ i₁ := by
          intro h
          have hv := congrArg Fin.val h
          simp [i₀, i₁] at hv
        obtain ⟨M₀, hM₀P, h0M₀⟩ := hPcov (Sum.inl (0, i₀)) (by simp [I])
        obtain ⟨M₁, hM₁P, h1M₁⟩ := hPcov (Sum.inl (0, i₁)) (by simp [I])
        have hMne : M₀ ≠ M₁ := fun h ↦
          hcaseA ⟨M₀, hM₀P, 0, i₀, i₁, hi01, h0M₀, h ▸ h1M₁⟩
        have hex_avoid : ∃ M ∈ P, ∃ i : Fin d,
            Sum.inl (0, i) ∈ M ∧ Sum.inr false ∉ M := by
          by_cases hs0 : Sum.inr false ∈ M₀
          · refine ⟨M₁, hM₁P, i₁, h1M₁, fun hs1 ↦ ?_⟩
            exact Finset.disjoint_left.mp (hPdisj M₀ hM₀P M₁ hM₁P hMne) hs0 hs1
          · exact ⟨M₀, hM₀P, i₀, h0M₀, hs0⟩
        obtain ⟨M, hMP, i, hiM, hno_s⟩ := hex_avoid
        have hcardM : 2 ≤ M.card :=
          two_le_card_of_isMinimalVanishingSubsum (hPmin M hMP) fun x _ ↦ (T x).ne_zero
        obtain ⟨y, hyM, hyne⟩ := Finset.exists_mem_ne (by omega : 1 < M.card) (Sum.inl (0, i))
        cases y with
        | inr b =>
          cases b
          · exact absurd hyM hno_s
          · exact absurd ⟨M, hMP, 0, i, hiM, hyM⟩ hcaseB
        | inl qj =>
          rcases qj with ⟨q, j⟩
          have hq0 : q ≠ 0 := by
            rintro rfl
            have hij : i ≠ j := fun h ↦ hyne (by simp [h])
            exact hcaseA ⟨M, hMP, 0, i, j, hij, hiM, hyM⟩
          by_cases hij : i ≠ j
          · have hH := hBM M hMP _ hiM _ hyM
            have hdiv_eq : G.rootUnit i ^ n 0 / G.rootUnit j ^ n q =
                (T (Sum.inl (0, i)) / T (Sum.inl (q, j))) * (uUnit q j / uUnit 0 i) := by
              apply Units.ext
              simp only [T, Sum.elim_inl, Units.val_mul, Units.val_div_eq_div_val,
                Units.val_pow_eq_pow_val]
              have hu0 : (uUnit 0 i : F) ≠ 0 := (uUnit 0 i).ne_zero
              have huq : (uUnit q j : F) ≠ 0 := (uUnit q j).ne_zero
              have hai : (G.rootUnit i : F) ≠ 0 := (G.rootUnit i).ne_zero
              have haj : (G.rootUnit j : F) ≠ 0 := (G.rootUnit j).ne_zero
              field_simp [hu0, huq, hai, haj]
            have hgh : Divisor.globalHeight hF (G.rootUnit i ^ n 0 / G.rootUnit j ^ n q) ≤
                B₁ + Divisor.globalHeight hF (uUnit q j / uUnit 0 i) := by
              rw [hdiv_eq]
              exact (Divisor.globalHeight_mul_le hF _ _).trans (Nat.add_le_add_right hH _)
            have hind' : IsMulIndepModConstants k F (G.rootUnit i) (G.rootUnit j) :=
              (areMulIndepModConstants_coe_units.mp (by simpa using hindep i j hij))
            have hmax := max_le_quotOfIndepBound hF
              (isIntegrallyClosedIn_of_isAlgClosed (k := k) (A := F)) hind' hgh
            have hn0 : n 0 ≤ quotOfIndepBound hF (G.rootUnit i) (G.rootUnit j)
                (B₁ + Divisor.globalHeight hF (uUnit q j / uUnit 0 i)) :=
              (le_max_left _ _).trans hmax
            have hind_le : n 0 ≤ C_indep := hn0.trans (Finset.le_sup
              (f := fun x : Fin (t + 1) × Fin d × Fin d ↦
                quotOfIndepBound hF (G.rootUnit x.2.1) (G.rootUnit x.2.2)
                  (B₁ + Divisor.globalHeight hF (uUnit x.1 x.2.2 / uUnit 0 x.2.1)))
              (Finset.mem_univ (q, i, j)))
            exact hind_le.trans ((le_max_left _ _).trans ((le_max_right _ _).trans
              (le_max_right _ _)))
          · push Not at hij
            subst hij
            have hH := hBM M hMP _ hiM _ hyM
            have h0ltq : (0 : Fin (t + 1)) < q := Fin.pos_iff_ne_zero.mpr hq0
            have hnq_lt : n q < n 0 := hn_anti h0ltq
            let b : ℕ := n 0 - n q
            have hb_pos : 1 ≤ b := by omega
            have hn0_eq : n 0 = n q + b := by omega
            have hpow : G.rootUnit i ^ b =
                (T (Sum.inl (0, i)) / T (Sum.inl (q, i))) * (uUnit q i / uUnit 0 i) := by
              apply Units.ext
              simp only [T, Sum.elim_inl, Units.val_mul, Units.val_div_eq_div_val,
                Units.val_pow_eq_pow_val, hn0_eq, pow_add]
              have hu0 : (uUnit 0 i : F) ≠ 0 := (uUnit 0 i).ne_zero
              have huq : (uUnit q i : F) ≠ 0 := (uUnit q i).ne_zero
              have hai : (G.rootUnit i : F) ≠ 0 := (G.rootUnit i).ne_zero
              field_simp [hu0, huq, hai, pow_ne_zero (n q) hai]
            have hmul : b * Divisor.globalHeight hF (G.rootUnit i) ≤ C_diff := by
              calc b * Divisor.globalHeight hF (G.rootUnit i)
                  = Divisor.globalHeight hF (G.rootUnit i ^ b) :=
                      (Divisor.globalHeight_pow hF _ _).symm
                _ = Divisor.globalHeight hF
                      ((T (Sum.inl (0, i)) / T (Sum.inl (q, i))) * (uUnit q i / uUnit 0 i)) := by
                      rw [hpow]
                _ ≤ Divisor.globalHeight hF (T (Sum.inl (0, i)) / T (Sum.inl (q, i))) +
                      Divisor.globalHeight hF (uUnit q i / uUnit 0 i) :=
                      Divisor.globalHeight_mul_le hF _ _
                _ ≤ C_diff := Nat.add_le_add hH (Finset.le_sup
                      (f := fun x : Fin (t + 1) × Fin d ↦
                        Divisor.globalHeight hF (uUnit x.1 x.2 / uUnit 0 x.2))
                      (Finset.mem_univ (q, i)))
            have h1 : 1 ≤ Divisor.globalHeight hF (G.rootUnit i) :=
              one_le_globalHeight_of_notMem_range hF (by simpa using hroots i)
            have hb_le : b ≤ C_diff := by nlinarith
            have htpos : 0 < t := by
              have hq_lt : (q : ℕ) < t + 1 := q.isLt
              have hq_pos : 0 < (q : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ hq0 (Fin.ext h0)
              omega
            let q' : Fin t := q.pred hq0
            have hq_eq : q = q'.succ := (Fin.succ_pred q hq0).symm
            have hqb_mem : (q', b) ∈ s_merge :=
              Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨hb_pos, hb_le⟩⟩
            let n' : Fin t → ℕ := fun r ↦ n r.succ
            have hn'_anti : StrictAnti n' := fun r₁ r₂ hr ↦ hn_anti (Fin.strictMono_succ hr)
            have hsum'_mem : (∑ r : Fin t, ∑ l : Fin d,
                (G.coeff l * Polynomial.aeval (G.root l)
                  (Polynomial.map (algebraMap ℕ k) (mergeA q' b r))) *
                  G.root l ^ n' r) + c ∈ sUnitSet S := by
              let f_new : Fin t → F := fun r ↦ ∑ l : Fin d,
                (G.coeff l * Polynomial.aeval (G.root l)
                  (Polynomial.map (algebraMap ℕ k) (mergeA q' b r))) * G.root l ^ n' r
              let f_old : Fin (t + 1) → F := fun r ↦ ∑ l : Fin d, u r l * G.root l ^ n r
              have hnew_split :=
                (Finset.add_sum_erase Finset.univ f_new (Finset.mem_univ q')).symm
              have hold_succ := Fin.sum_univ_succ f_old
              have hold_erase := (Finset.add_sum_erase Finset.univ (fun r : Fin t ↦ f_old r.succ)
                (Finset.mem_univ q')).symm
              have hrest : ∑ r ∈ Finset.univ.erase q', f_new r =
                  ∑ r ∈ Finset.univ.erase q', f_old r.succ := by
                refine Finset.sum_congr rfl fun r hr ↦ ?_
                have hrne : r ≠ q' := Finset.ne_of_mem_erase hr
                simp only [f_new, f_old, mergeA, Function.update_of_ne hrne, u, n']
              have hhead : f_new q' = f_old 0 + f_old q'.succ := by
                dsimp only [f_new, f_old, mergeA, u, n']
                rw [Function.update_self, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun l _ ↦ ?_
                rw [← hq_eq, hn0_eq, pow_add]
                simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
                  Polynomial.map_X, map_add, map_mul, map_pow, Polynomial.aeval_X]
                ring
              have heq_sum : (∑ r : Fin t, f_new r) + c = (∑ r : Fin (t + 1), f_old r) + c := by
                rw [hnew_split, hrest, hhead, hold_succ, hold_erase]
                ring
              change (∑ r : Fin t, f_new r) + c ∈ sUnitSet S
              rw [heq_sum]
              exact hmem
            have hnq' : n' q' ≤ C_merge := hC_merge (q', b) hqb_mem n' hn'_anti hsum'_mem q'
            have hnq_le : n q ≤ C_merge := by
              simpa [n', hq_eq] using hnq'
            have hn0_le : n 0 ≤ C_merge + C_diff := by omega
            exact hn0_le.trans ((le_max_right _ _).trans ((le_max_right _ _).trans
              (le_max_right _ _)))

/-- Effective multi-summand $S$-unit finiteness bound: for any `t : ℕ`, non-degenerate simple
linear recurrence `G` of order `d ≥ 2` over `F / k` (`k` algebraically closed of characteristic
zero) whose roots are non-constant and pairwise multiplicatively independent modulo `k`, and any
finite set of places `S`, there exists an effectively computable constant `C : ℕ` such that
`G (n 0) + ⋯ + G (n (t - 1)) ∈ sUnitSet S` with `n 0 > ⋯ > n (t - 1)` implies `n p ≤ C` for all
`p : Fin t`. -/
theorem exists_bound_sum_mem_sUnitSet {k F : Type*} [Field k] [Field F] [Algebra k F]
    [CharZero k] [IsAlgClosed k] (hF : IsFunctionField k F) (S : Finset (Place k F)) {d : ℕ}
    {G : SimpleLinearRecurrence F d} (hd : 2 ≤ d) (hnondeg : G.IsNondegenerate k)
    (hroots : ∀ i : Fin d, G.root i ∉ Set.range (algebraMap k F))
    (hindep : ∀ i j : Fin d, i ≠ j → AreMulIndepModConstants k (G.root i) (G.root j))
    (t : ℕ) :
    ∃ C : ℕ, ∀ n : Fin t → ℕ, StrictAnti n →
      (∑ p : Fin t, G (n p)) ∈ sUnitSet S → ∀ p : Fin t, n p ≤ C := by
  obtain ⟨C, hC⟩ := exists_bound_polyTwisted_add_const_sum_mem_sUnitSet hF S hd hnondeg hroots
    hindep t 0 (fun _ ↦ 1) (fun _ ↦ one_ne_zero)
  refine ⟨C, fun n hanti hmem p ↦ hC n hanti ?_ p⟩
  simpa [SimpleLinearRecurrence.coe_apply] using hmem

/-- Maximum-over-indices form of the multi-summand $S$-unit finiteness bound, matching
$\max_i n_i \le C$. -/
theorem exists_bound_sup_le_of_sum_mem_sUnitSet {k F : Type*} [Field k] [Field F] [Algebra k F]
    [CharZero k] [IsAlgClosed k] (hF : IsFunctionField k F) (S : Finset (Place k F)) {d : ℕ}
    {G : SimpleLinearRecurrence F d} (hd : 2 ≤ d) (hnondeg : G.IsNondegenerate k)
    (hroots : ∀ i : Fin d, G.root i ∉ Set.range (algebraMap k F))
    (hindep : ∀ i j : Fin d, i ≠ j → AreMulIndepModConstants k (G.root i) (G.root j))
    (t : ℕ) :
    ∃ C : ℕ, ∀ n : Fin t → ℕ, StrictAnti n →
      (∑ p : Fin t, G (n p)) ∈ sUnitSet S → Finset.univ.sup n ≤ C := by
  obtain ⟨C, hC⟩ := exists_bound_sum_mem_sUnitSet hF S hd hnondeg hroots hindep t
  exact ⟨C, fun n hanti hmem ↦ Finset.sup_le fun p _ ↦ hC n hanti hmem p⟩

end MultiSummands

/-! ### 2. Concrete joint non-vacuity and sharpness witnesses on `RatFunc ℂ` -/

section RatFuncWitnesses

private theorem ord_infty_X_sub_one {k : Type*} [Field k] :
    (Place.infty k).ord ((RatFunc.X : RatFunc k) - 1) = -1 := by
  have heq : (RatFunc.X : RatFunc k) - 1 =
      algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C 1) := by
    simp [RatFunc.algebraMap_X]
  rw [Place.ord_infty, heq, RatFunc.intDegree_polynomial, Polynomial.natDegree_X_sub_C]
  norm_num

private theorem X_sub_one_ne_zero {k : Type*} [Field k] :
    (RatFunc.X : RatFunc k) - 1 ≠ 0 := by
  intro h
  have hord := congrArg (Place.infty k).ord h
  rw [ord_infty_X_sub_one, Place.ord_zero] at hord
  omega

private theorem notMem_range_of_ord_infty_ne_zero {k : Type*} [Field k] {f : RatFunc k}
    (hord : (Place.infty k).ord f ≠ 0) :
    f ∉ Set.range (algebraMap k (RatFunc k)) := by
  rintro ⟨c, rfl⟩
  rw [Place.ord_algebraMap] at hord
  exact hord rfl

/-- **Joint non-vacuity witness on `RatFunc ℂ`**: the recurrence $G_n = X^n + (X - 1)^n$ of
order $d = 2$ over $\mathbb{C}(X)$ simultaneously satisfies non-degeneracy, non-constant roots, and
pairwise multiplicative independence modulo $\mathbb{C}$, while $G_0 = 2$, $G_1 + G_0 = 2X + 1$,
and $G_2 + G_1 + G_0 = 2(X^2 + 1)$ all lie in $\mathcal{O}_S^*$ for the finite place set
$S = \{\infty, X + \frac{1}{2}, X - i, X + i\}$. -/
theorem joint_nonvacuity_ratFunc_complex :
    ∃ (G : SimpleLinearRecurrence (RatFunc ℂ) 2) (S : Finset (Place ℂ (RatFunc ℂ))),
      (∀ n : ℕ, G n = (RatFunc.X : RatFunc ℂ) ^ n + ((RatFunc.X : RatFunc ℂ) - 1) ^ n) ∧
      G.IsNondegenerate ℂ ∧
      (∀ i : Fin 2, G.root i ∉ Set.range (algebraMap ℂ (RatFunc ℂ))) ∧
      (∀ i j : Fin 2, i ≠ j → AreMulIndepModConstants ℂ (G.root i) (G.root j)) ∧
      G 0 ∈ sUnitSet S ∧
      G 1 + G 0 ∈ sUnitSet S ∧
      G 2 + G 1 + G 0 ∈ sUnitSet S := by
  classical
  let Xr : RatFunc ℂ := RatFunc.X
  have hX0 : Xr ≠ 0 := RatFunc.X_ne_zero
  have hX1 : Xr - 1 ≠ 0 := X_sub_one_ne_zero
  have hinj : Function.Injective ![Xr, Xr - 1] := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      have h01 : Xr = Xr - 1 := hij
      exact one_ne_zero (by linear_combination h01 : (1 : RatFunc ℂ) = 0)
    · exfalso
      have h10 : Xr - 1 = Xr := hij
      exact one_ne_zero (by linear_combination -h10 : (1 : RatFunc ℂ) = 0)
    · rfl
  let G : SimpleLinearRecurrence (RatFunc ℂ) 2 :=
    { coeff := ![1, 1]
      root := ![Xr, Xr - 1]
      coeff_ne_zero := fun i ↦ by fin_cases i <;> exact one_ne_zero
      root_ne_zero := fun i ↦ by
        fin_cases i
        · exact hX0
        · exact hX1
      root_injective := hinj }
  let Pinf : Place ℂ (RatFunc ℂ) := Place.infty ℂ
  let Phalf : Place ℂ (RatFunc ℂ) :=
    Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C (-1 / 2 : ℂ))
  let Pi : Place ℂ (RatFunc ℂ) :=
    Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C Complex.I)
  let Pni : Place ℂ (RatFunc ℂ) :=
    Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C (-Complex.I))
  let S : Finset (Place ℂ (RatFunc ℂ)) := {Pinf, Phalf, Pi, Pni}
  have hind01 : AreMulIndepModConstants ℂ Xr (Xr - 1) := by
    have hmul := isMulIndepModConstants_X_X_sub_one (k := ℂ) hX1
    rw [← areMulIndepModConstants_coe_units] at hmul
    simpa [Xr] using hmul
  have hindep : ∀ i j : Fin 2, i ≠ j → AreMulIndepModConstants ℂ (G.root i) (G.root j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simpa [G] using hind01
    · simpa [G] using hind01.symm
    · exact absurd rfl hij
  have hnondeg : G.IsNondegenerate ℂ := by
    rw [SimpleLinearRecurrence.isNondegenerate_iff]
    intro i j hij
    exact (hindep i j hij).div_notMem_range
  have hroots : ∀ i : Fin 2, G.root i ∉ Set.range (algebraMap ℂ (RatFunc ℂ)) := by
    intro i
    fin_cases i
    · exact notMem_range_of_ord_infty_ne_zero (by
        simp [G, Xr, Place.ord_infty, RatFunc.intDegree_X])
    · refine notMem_range_of_ord_infty_ne_zero ?_
      change (Place.infty ℂ).ord (G.root 1) ≠ 0
      dsimp [G, Xr]
      rw [ord_infty_X_sub_one]
      norm_num
  have hG_eval : ∀ n : ℕ, G n = Xr ^ n + (Xr - 1) ^ n := fun n ↦ by
    simp [G, Fin.sum_univ_two]
  have h2ne : algebraMap ℂ (RatFunc ℂ) (2 : ℂ) ≠ 0 :=
    (map_ne_zero (algebraMap ℂ (RatFunc ℂ))).mpr (by norm_num)
  have hG0 : G 0 ∈ sUnitSet S := by
    have heq : G 0 = algebraMap ℂ (RatFunc ℂ) (2 : ℂ) := by
      rw [hG_eval 0]
      simp only [pow_zero, map_ofNat]
      norm_num
    rw [heq, mem_sUnitSet_iff]
    exact ⟨h2ne, fun P _ ↦ Place.ord_algebraMap P _⟩
  have hG10 : G 1 + G 0 ∈ sUnitSet S := by
    have hfac : G 1 + G 0 =
        algebraMap ℂ (RatFunc ℂ) (2 : ℂ) * (Xr - RatFunc.C (-1 / 2 : ℂ)) := by
      rw [hG_eval 1, hG_eval 0, RatFunc.algebraMap_eq_C]
      simp only [pow_one, pow_zero, map_ofNat, map_div₀, map_neg, map_one]
      ring
    have hx_half : Xr - RatFunc.C (-1 / 2 : ℂ) ≠ 0 := RatFunc.X_sub_C_ne_zero (-1 / 2 : ℂ)
    rw [hfac, mem_sUnitSet_iff]
    refine ⟨mul_ne_zero h2ne hx_half, fun P hPS ↦ ?_⟩
    have hPinf : P ≠ Pinf := fun h ↦ hPS (by simp [S, h])
    have hPhalf : P ≠ Phalf := fun h ↦ hPS (by simp [S, h])
    rw [P.ord_mul h2ne hx_half, Place.ord_algebraMap,
      Place.ord_X_sub_C_eq_zero_of_ne (-1 / 2 : ℂ) hPhalf hPinf, add_zero]
  have hG210 : G 2 + G 1 + G 0 ∈ sUnitSet S := by
    have hfac : G 2 + G 1 + G 0 = algebraMap ℂ (RatFunc ℂ) (2 : ℂ) *
        ((Xr - RatFunc.C Complex.I) * (Xr - RatFunc.C (-Complex.I))) := by
      rw [hG_eval 2, hG_eval 1, hG_eval 0, RatFunc.algebraMap_eq_C]
      have hI2 : (RatFunc.C Complex.I) ^ 2 = -1 := by
        rw [← map_pow, Complex.I_sq, map_neg, map_one]
      simp only [pow_one, pow_zero, map_ofNat, map_neg]
      linear_combination 2 * hI2
    have hxI : Xr - RatFunc.C Complex.I ≠ 0 := RatFunc.X_sub_C_ne_zero Complex.I
    have hxNI : Xr - RatFunc.C (-Complex.I) ≠ 0 := RatFunc.X_sub_C_ne_zero (-Complex.I)
    rw [hfac, mem_sUnitSet_iff]
    refine ⟨mul_ne_zero h2ne (mul_ne_zero hxI hxNI), fun P hPS ↦ ?_⟩
    have hPinf : P ≠ Pinf := fun h ↦ hPS (by simp [S, h])
    have hPi : P ≠ Pi := fun h ↦ hPS (by simp [S, h])
    have hPni : P ≠ Pni := fun h ↦ hPS (by simp [S, h])
    rw [P.ord_mul h2ne (mul_ne_zero hxI hxNI), P.ord_mul hxI hxNI, Place.ord_algebraMap,
      Place.ord_X_sub_C_eq_zero_of_ne Complex.I hPi hPinf,
      Place.ord_X_sub_C_eq_zero_of_ne (-Complex.I) hPni hPinf]
    ring
  exact ⟨G, S, hG_eval, hnondeg, hroots, hindep, hG0, hG10, hG210⟩

/-- **Sharpness of non-degeneracy on `RatFunc ℂ`**: for the degenerate simple linear recurrence
$G_n = X^n + (2X)^n$ of order $d = 2$ (distinct non-constant characteristic roots $X \neq 2X$,
failing only non-degeneracy since $2X / X = 2 \in \mathbb{C}$) and
$S = \{\infty, P_X\}$, every value $G_n = (1 + 2^n) X^n$ lies in $\mathcal{O}_S^*$ for all
$n \in \mathbb{N}$, so no upper bound $C$ on $n$ exists. -/
theorem nondegeneracy_sharpness_ratFunc_complex :
    ∃ (G : SimpleLinearRecurrence (RatFunc ℂ) 2) (S : Finset (Place ℂ (RatFunc ℂ))),
      (∀ P : Place ℂ (RatFunc ℂ), P ∈ S ↔
        P = Place.infty ℂ ∨ P = Place.adicOfIrreducible (Polynomial.irreducible_X (R := ℂ))) ∧
      (∀ n : ℕ, G n = (RatFunc.X : RatFunc ℂ) ^ n + (2 * (RatFunc.X : RatFunc ℂ)) ^ n) ∧
      (∀ i : Fin 2, G.root i ∉ Set.range (algebraMap ℂ (RatFunc ℂ))) ∧
      ¬ G.IsNondegenerate ℂ ∧
      (∀ n : ℕ, G n ∈ sUnitSet S) ∧
      ¬ ∃ C : ℕ, ∀ n : ℕ, G n ∈ sUnitSet S → n ≤ C := by
  classical
  let Xr : RatFunc ℂ := RatFunc.X
  have h2ne : (algebraMap ℂ (RatFunc ℂ) (2 : ℂ)) ≠ 0 :=
    (map_ne_zero (algebraMap ℂ (RatFunc ℂ))).mpr (by norm_num)
  have h2X0 : 2 * Xr ≠ 0 := by
    have heq : (2 : RatFunc ℂ) = algebraMap ℂ (RatFunc ℂ) (2 : ℂ) := by simp [map_ofNat]
    rw [heq]
    exact mul_ne_zero h2ne RatFunc.X_ne_zero
  have hinj : Function.Injective ![Xr, 2 * Xr] := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      have h01 : Xr = 2 * Xr := hij
      exact RatFunc.X_ne_zero (by linear_combination -h01 : Xr = 0)
    · exfalso
      have h10 : 2 * Xr = Xr := hij
      exact RatFunc.X_ne_zero (by linear_combination h10 : Xr = 0)
    · rfl
  let G : SimpleLinearRecurrence (RatFunc ℂ) 2 :=
    { coeff := ![1, 1]
      root := ![Xr, 2 * Xr]
      coeff_ne_zero := fun i ↦ by fin_cases i <;> exact one_ne_zero
      root_ne_zero := fun i ↦ by
        fin_cases i
        · exact RatFunc.X_ne_zero
        · exact h2X0
      root_injective := hinj }
  let Pinf : Place ℂ (RatFunc ℂ) := Place.infty ℂ
  let PX : Place ℂ (RatFunc ℂ) := Place.adicOfIrreducible (Polynomial.irreducible_X (R := ℂ))
  let S : Finset (Place ℂ (RatFunc ℂ)) := {Pinf, PX}
  have hS_iff : ∀ P : Place ℂ (RatFunc ℂ), P ∈ S ↔ P = Pinf ∨ P = PX := fun P ↦ by
    simp [S]
  have hG_eval : ∀ n : ℕ, G n = Xr ^ n + (2 * Xr) ^ n := fun n ↦ by
    simp [G, Fin.sum_univ_two]
  have hroots : ∀ i : Fin 2, G.root i ∉ Set.range (algebraMap ℂ (RatFunc ℂ)) := by
    intro i
    fin_cases i
    · exact notMem_range_of_ord_infty_ne_zero (by
        simp [G, Xr, Place.ord_infty, RatFunc.intDegree_X])
    · refine notMem_range_of_ord_infty_ne_zero ?_
      change (Place.infty ℂ).ord (G.root 1) ≠ 0
      have heq : G.root 1 = algebraMap ℂ (RatFunc ℂ) (2 : ℂ) * Xr := by
        simp [G, map_ofNat]
      rw [heq, (Place.infty ℂ).ord_mul h2ne RatFunc.X_ne_zero, Place.ord_algebraMap,
        Place.ord_infty, RatFunc.intDegree_X]
      norm_num
  have hnot_nondeg : ¬ G.IsNondegenerate ℂ := by
    rw [SimpleLinearRecurrence.isNondegenerate_iff]
    push Not
    refine ⟨1, 0, by decide, (2 : ℂ), ?_⟩
    simp only [G, Matrix.cons_val_one, Matrix.cons_val_zero, map_ofNat]
    have hX : Xr ≠ 0 := RatFunc.X_ne_zero
    field_simp [hX]
  have hall : ∀ n : ℕ, G n ∈ sUnitSet S := by
    intro n
    let c_n : ℂ := 1 + (2 : ℂ) ^ n
    have hcn_pos : (0 : ℝ) < 1 + (2 : ℝ) ^ n := by positivity
    have hcn_ne : c_n ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [c_n, Complex.add_re, Complex.one_re, Complex.zero_re] at hre
      have hpow_re : ((2 : ℂ) ^ n).re = (2 : ℝ) ^ n := by
        have heq : (2 : ℂ) ^ n = ((2 ^ n : ℝ) : ℂ) := by push_cast; rfl
        rw [heq, Complex.ofReal_re]
      linarith
    have hc_alg : algebraMap ℂ (RatFunc ℂ) c_n ≠ 0 :=
      (map_ne_zero (algebraMap ℂ (RatFunc ℂ))).mpr hcn_ne
    have hXn : Xr ^ n ≠ 0 := pow_ne_zero n RatFunc.X_ne_zero
    have heq : G n = algebraMap ℂ (RatFunc ℂ) c_n * Xr ^ n := by
      rw [hG_eval n]
      simp only [c_n, map_add, map_one, map_pow, map_ofNat]
      ring
    rw [heq, mem_sUnitSet_iff]
    refine ⟨mul_ne_zero hc_alg hXn, fun P hPS ↦ ?_⟩
    have hPinf : P ≠ Pinf := fun h ↦ hPS ((hS_iff P).mpr (Or.inl h))
    have hPX : P ≠ PX := fun h ↦ hPS ((hS_iff P).mpr (Or.inr h))
    rw [P.ord_mul hc_alg hXn, Place.ord_algebraMap, P.ord_pow,
      Place.ord_X_eq_zero_of_ne hPX hPinf]
    ring
  have hnobound : ¬ ∃ C : ℕ, ∀ n : ℕ, G n ∈ sUnitSet S → n ≤ C := by
    rintro ⟨C, hC⟩
    have hle := hC (C + 1) (hall (C + 1))
    omega
  exact ⟨G, S, hS_iff, hG_eval, hroots, hnot_nondeg, hall, hnobound⟩

/-- **Sharpness of multiplicative independence on `RatFunc ℂ`**: taking $\gamma = X$
and $\delta = X^2$ in $\mathbb{C}(X) \setminus \mathbb{C}$, multiplicative independence fails
since $\gamma^2 \delta^{-1} = 1 \in \mathbb{C}$, and $\mathcal{H}(\gamma^{2m} / \delta^m) = 0
\le 0$ for all $m \in \mathbb{N}$, so no upper bound $C$ on $\max(n, m)$ exists for $L = 0$. -/
theorem mulIndep_sharpness_ratFunc_complex :
    let γ : RatFunc ℂ := RatFunc.X
    let δ : RatFunc ℂ := RatFunc.X ^ 2
    γ ∉ Set.range (algebraMap ℂ (RatFunc ℂ)) ∧
    δ ∉ Set.range (algebraMap ℂ (RatFunc ℂ)) ∧
    ¬ AreMulIndepModConstants ℂ γ δ ∧
    (∀ m : ℕ,
      Divisor.extGlobalHeight (IsFunctionField.ratFunc ℂ) (γ ^ (2 * m) / δ ^ m) = 0) ∧
    ¬ ∃ C : ℕ, ∀ n m : ℕ,
      Divisor.extGlobalHeight (IsFunctionField.ratFunc ℂ) (γ ^ n / δ ^ m) ≤ (0 : WithTop ℕ) →
        max n m ≤ C := by
  dsimp only
  set γ : RatFunc ℂ := RatFunc.X
  set δ : RatFunc ℂ := RatFunc.X ^ 2
  have hγ : γ ∉ Set.range (algebraMap ℂ (RatFunc ℂ)) :=
    notMem_range_of_ord_infty_ne_zero (by simp [γ, Place.ord_infty, RatFunc.intDegree_X])
  have hδ : δ ∉ Set.range (algebraMap ℂ (RatFunc ℂ)) :=
    notMem_range_of_ord_infty_ne_zero (by
      simp [δ, (Place.infty ℂ).ord_pow, Place.ord_infty, RatFunc.intDegree_X])
  have hnot_ind : ¬ AreMulIndepModConstants ℂ γ δ := by
    rw [areMulIndepModConstants_iff]
    push Not
    refine ⟨2, -1, ⟨1, ?_⟩, fun _ ↦ by decide⟩
    have hX : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
    simp only [γ, δ, map_one, zpow_neg_one, zpow_two]
    field_simp [hX]
  have hH0 : ∀ m : ℕ,
      Divisor.extGlobalHeight (IsFunctionField.ratFunc ℂ) (γ ^ (2 * m) / δ ^ m) = 0 := by
    intro m
    have hX : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
    have heq : γ ^ (2 * m) / δ ^ m = 1 := by
      simp only [γ, δ, ← pow_mul]
      exact div_self (pow_ne_zero (2 * m) hX)
    rw [heq, Divisor.extGlobalHeight_eq_zero_iff_mem_range_algebraMap
      (IsFunctionField.ratFunc ℂ) (isIntegrallyClosedIn_of_isAlgClosed (k := ℂ) (A := RatFunc ℂ))
      one_ne_zero]
    exact ⟨1, map_one _⟩
  have hnobound : ¬ ∃ C : ℕ, ∀ n m : ℕ,
      Divisor.extGlobalHeight (IsFunctionField.ratFunc ℂ) (γ ^ n / δ ^ m) ≤ (0 : WithTop ℕ) →
        max n m ≤ C := by
    rintro ⟨C, hC⟩
    have hle := hC (2 * (C + 1)) (C + 1) (by rw [hH0 (C + 1)])
    have hlt : C < max (2 * (C + 1)) (C + 1) :=
      lt_of_lt_of_le (Nat.lt_succ_self C) (le_max_right _ _)
    omega
  exact ⟨hγ, hδ, hnot_ind, hH0, hnobound⟩

end RatFuncWitnesses

end Papers.arxiv_2111_05085
