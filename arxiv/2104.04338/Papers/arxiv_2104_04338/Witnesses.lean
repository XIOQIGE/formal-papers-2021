module

/- Source paper attribution (adapted work):
   Adapted from: Guoce Xin and Yingrui Zhang, "The q,t-symmetry of the generalized q,t-Catalan
   number C_{(k_1,k_2,k_3)}(q,t) and C_{(k,k,k,k)}(q,t)", arXiv:2104.04338 (v2),
   https://arxiv.org/abs/2104.04338. Copyright (c) 2021-2022 Guoce Xin and Yingrui Zhang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors is implied.
-/

public import Papers.arxiv_2104_04338.BijectiveThree

/-!
# Intended-Domain Benchmarks, Subcase Witnesses, and Length-$4$ Asymmetry Counterexamples

This module establishes non-degenerate intended-domain benchmarks, exhaustive branch-inhabitation
witnesses, and hypothesis-sharpness counterexamples for the generalized $\vec{k}$-Dyck path
carriers, bijective involutions, and $q,t$-Catalan polynomials of Xin and Zhang
(`arXiv:2104.04338v2`):

- **Classical Catalan and Fuss--Catalan benchmarks (`card_kDyckPath_ones_four`,
  `card_kDyckPath_twos_four`, `kDyckPathTwosFourWitness`)**: Verifies that `KDyckPath ![1, 1, 1, 1]`
  has cardinality $14$ (classical Catalan number $C_4$) and `KDyckPath ![2, 2, 2, 2]` has
  cardinality $55$ (Fuss--Catalan number $\frac{1}{2 \cdot 4 + 1}\binom{12}{4}$), and exhibits an
  explicit $2^4$-Dyck path with strictly positive unequal area and bounce (`area = 11`,
  `bounce = 1`).
- **Bijective involution subcase inhabitation (`exists_all_cases_phiLe_341`,
  `not_exists_isCaseL22_241`, `exists_all_cases_psiGt_421`, `partition421`)**: Verifies that all
  four branches `IsCaseL11`, `IsCaseL12`, `IsCaseL21`, `IsCaseL22` of `phiLe` ($a \le c$) are
  inhabited on `KDyckPath ![3, 4, 1]` (while proving the sharp bound `2 * a ≤ c + 1` explaining why
  `KDyckPath ![2, 4, 1]` inhabits `L11`, `L12`, `L21` and excludes `L22`), that all six branches
  `IsCaseG11`..`IsCaseG32` of `psiGt` ($c < a$) are inhabited on `KDyckPath ![4, 2, 1]`, and that
  the partition `partition421` of $7$ into three distinct positive parts $\{4, 2, 1\}$ has
  $q,t$-symmetric partition polynomial $C_{(4,2,1)}(q, t) = C_{(4,2,1)}(t, q)$.
- **Length-$4$ ordered-vector and partition asymmetry (`qtCatalanVec_1211_not_symm`,
  `qtCatalanVecPoly_1211_not_symm`, `partition3111`, `qtCatalanPartition_3111_not_symm`)**: Proves
  that $C_{(1,2,1,1)}(2, 3) = 24895 \ne 25039 = C_{(1,2,1,1)}(3, 2)$ (refuting $q,t$-symmetry of
  both $C_{(1,2,1,1)}(q, t)$ and its universal polynomial `qtCatalanVecPoly ![1, 2, 1, 1]`), and
  constructs the length-$4$ integer partition $\lambda = (3, 1, 1, 1)$ of $6$ satisfying
  $C_{(3,1,1,1)}(2, 3) = 2448784 \ne 2447776 = C_{(3,1,1,1)}(3, 2)$, confirming that partition-level
  $q,t$-symmetry fails in general when $\ell(\lambda) \ge 4$.

## Main declarations

- `Papers.arxiv_2104_04338.card_kDyckPath_ones_four`,
  `Papers.arxiv_2104_04338.qtCatalanUnif_four_one_eq`
- `Papers.arxiv_2104_04338.card_kDyckPath_twos_four`,
  `Papers.arxiv_2104_04338.qtCatalanUnif_four_two_eq`
- `Papers.arxiv_2104_04338.kDyckPathTwosFourWitness`,
  `Papers.arxiv_2104_04338.area_kDyckPathTwosFourWitness`,
  `Papers.arxiv_2104_04338.bounce_kDyckPathTwosFourWitness`,
  `Papers.arxiv_2104_04338.exists_kDyckPath_twos_four_pos_area_ne_bounce`
- `Papers.arxiv_2104_04338.exists_isCaseL11_241`,
  `Papers.arxiv_2104_04338.exists_isCaseL12_241`,
  `Papers.arxiv_2104_04338.exists_isCaseL21_241`,
  `Papers.arxiv_2104_04338.not_exists_isCaseL22_of_two_mul_le_succ`,
  `Papers.arxiv_2104_04338.not_exists_isCaseL22_241`,
  `Papers.arxiv_2104_04338.exists_all_cases_phiLe_341`
- `Papers.arxiv_2104_04338.exists_isCaseG11_421`,
  `Papers.arxiv_2104_04338.exists_isCaseG12_421`,
  `Papers.arxiv_2104_04338.exists_isCaseG21_421`,
  `Papers.arxiv_2104_04338.exists_isCaseG22_421`,
  `Papers.arxiv_2104_04338.exists_isCaseG31_421`,
  `Papers.arxiv_2104_04338.exists_isCaseG32_421`,
  `Papers.arxiv_2104_04338.exists_all_cases_psiGt_421`
- `Papers.arxiv_2104_04338.partition421`,
  `Papers.arxiv_2104_04338.partition421_parts_card`,
  `Papers.arxiv_2104_04338.partition421_parts_nodup`,
  `Papers.arxiv_2104_04338.qtCatalanPartition_421_symm`
- `Papers.arxiv_2104_04338.card_kDyckPath_1211`,
  `Papers.arxiv_2104_04338.qtCatalanVec_1211_not_symm`,
  `Papers.arxiv_2104_04338.qtCatalanVecPoly_1211_not_symm`
- `Papers.arxiv_2104_04338.partition3111`,
  `Papers.arxiv_2104_04338.partition3111_parts_card`,
  `Papers.arxiv_2104_04338.qtCatalanPartition_3111_eq`,
  `Papers.arxiv_2104_04338.qtCatalanPartition_3111_two_three_ne`,
  `Papers.arxiv_2104_04338.qtCatalanPartition_3111_not_symm`

## Source correspondence

Source preprint: Guoce Xin and Yingrui Zhang, `arXiv:2104.04338v2` (`Qtsym34K2.tex`), Section 1
(pp. 1--2, failure of $q,t$-symmetry for $\ell(\lambda) \ge 4$ and length-$3$ partition corollary),
Section 3 (``, pp. 5--11, subcases of $\varphi$ and $\psi$), Section 4
(``, p. 11, uniform $k^4$-Dyck paths), and Section 5 (p. 14).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_04338

/-! ### Finite-Domain Reduction for General Length-$4$ $\vec{k}$-Dyck Paths -/

private lemma sum_Iic_vec4 (f : Fin 4 → ℕ) :
    (∑ i ∈ Finset.Iic (0 : Fin 4), f i) = f 0 ∧
      (∑ i ∈ Finset.Iic (1 : Fin 4), f i) = f 0 + f 1 ∧
      (∑ i ∈ Finset.Iic (2 : Fin 4), f i) = f 0 + f 1 + f 2 ∧
      (∑ i ∈ Finset.Iic (3 : Fin 4), f i) = f 0 + f 1 + f 2 + f 3 := by
  have h0 : Finset.Iic (0 : Fin 4) = {0} := by decide
  have h1 : Finset.Iic (1 : Fin 4) = {0, 1} := by decide
  have h2 : Finset.Iic (2 : Fin 4) = insert 0 {1, 2} := by decide
  have h3 : Finset.Iic (3 : Fin 4) = Finset.univ := by decide
  exact ⟨by rw [h0, Finset.sum_singleton], by rw [h1, Finset.sum_pair (by decide)],
    by rw [h2, Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc],
    by rw [h3, Fin.sum_univ_four]⟩
private lemma prefix_vec4_iff (f g : Fin 4 → ℕ) :
    (∀ m : Fin 4, (∑ i ∈ Finset.Iic m, f i) ≤ ∑ i ∈ Finset.Iic m, g i) ↔
      f 0 ≤ g 0 ∧ f 0 + f 1 ≤ g 0 + g 1 ∧ f 0 + f 1 + f 2 ≤ g 0 + g 1 + g 2 ∧
        f 0 + f 1 + f 2 + f 3 ≤ g 0 + g 1 + g 2 + g 3 := by
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  change ((∑ i ∈ Finset.Iic (0 : Fin 4), f i) ≤ ∑ i ∈ Finset.Iic (0 : Fin 4), g i) ∧
    ((∑ i ∈ Finset.Iic (1 : Fin 4), f i) ≤ ∑ i ∈ Finset.Iic (1 : Fin 4), g i) ∧
    ((∑ i ∈ Finset.Iic (2 : Fin 4), f i) ≤ ∑ i ∈ Finset.Iic (2 : Fin 4), g i) ∧
    ((∑ i ∈ Finset.Iic (3 : Fin 4), f i) ≤ ∑ i ∈ Finset.Iic (3 : Fin 4), g i) ↔ _
  rw [(sum_Iic_vec4 f).1, (sum_Iic_vec4 g).1, (sum_Iic_vec4 f).2.1, (sum_Iic_vec4 g).2.1,
    (sum_Iic_vec4 f).2.2.1, (sum_Iic_vec4 g).2.2.1, (sum_Iic_vec4 f).2.2.2, (sum_Iic_vec4 g).2.2.2]
private lemma blueSteps_vec4_bounds {k₀ k₁ k₂ k₃ : ℕ} (D : KDyckPath ![k₀, k₁, k₂, k₃]) :
    D.blueSteps 0 ≤ k₀ ∧ D.blueSteps 0 + D.blueSteps 1 ≤ k₀ + k₁ ∧
      D.blueSteps 0 + D.blueSteps 1 + D.blueSteps 2 ≤ k₀ + k₁ + k₂ ∧
      D.blueSteps 0 + D.blueSteps 1 + D.blueSteps 2 + D.blueSteps 3 = k₀ + k₁ + k₂ + k₃ := by
  have hp := (prefix_vec4_iff D.blueSteps ![k₀, k₁, k₂, k₃]).mp D.prefix_le
  have hs := D.sum_eq; rw [Fin.sum_univ_four, Fin.sum_univ_four] at hs; dsimp at hp hs; omega
private def validTriples4 (k₀ k₁ k₂ : ℕ) :
    Finset (Fin (k₀ + 1) × Fin (k₀ + k₁ + 1) × Fin (k₀ + k₁ + k₂ + 1)) :=
  Finset.univ.filter fun abc ↦
    abc.1.1 + abc.2.1.1 ≤ k₀ + k₁ ∧ abc.1.1 + abc.2.1.1 + abc.2.2.1 ≤ k₀ + k₁ + k₂
private def blueSteps4SubEquiv (k : ℕ) :
    { abc : ℕ × ℕ × ℕ //
      abc.1 ≤ k ∧ abc.2.1 ≤ 2 * k - abc.1 ∧ abc.2.2 ≤ 3 * k - abc.1 - abc.2.1 } ≃
      { abc // abc ∈ validTriples4 k k k } where
  toFun x := ⟨(⟨x.1.1, by omega⟩, ⟨x.1.2.1, by omega⟩, ⟨x.1.2.2, by omega⟩), by
    simp only [validTriples4, Finset.mem_filter, Finset.mem_univ, true_and]; omega⟩
  invFun y := ⟨(y.1.1.1, y.1.2.1.1, y.1.2.2.1), by
    have hy := y.2; simp only [validTriples4, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    dsimp only; exact ⟨Nat.lt_succ_iff.mp y.1.1.2, by omega, by omega⟩⟩
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext <;> rfl
private def kDyckPathEquivValidTriples4 (k₀ k₁ k₂ k₃ : ℕ) :
    KDyckPath ![k₀, k₁, k₂, k₃] ≃ { abc // abc ∈ validTriples4 k₀ k₁ k₂ } where
  toFun D :=
    have hb := blueSteps_vec4_bounds D
    ⟨(⟨D.blueSteps 0, by omega⟩, ⟨D.blueSteps 1, by omega⟩, ⟨D.blueSteps 2, by omega⟩), by
      simp only [validTriples4, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hb.2.1, hb.2.2.1⟩⟩
  invFun y :=
    have hy : y.1.1.1 + y.1.2.1.1 ≤ k₀ + k₁ ∧
        y.1.1.1 + y.1.2.1.1 + y.1.2.2.1 ≤ k₀ + k₁ + k₂ := by
      simpa only [validTriples4, Finset.mem_filter, Finset.mem_univ, true_and] using y.2
    have h0 : y.1.1.1 ≤ k₀ := Nat.lt_succ_iff.mp y.1.1.2
    ⟨![y.1.1.1, y.1.2.1.1, y.1.2.2.1, k₀ + k₁ + k₂ + k₃ - y.1.1.1 - y.1.2.1.1 - y.1.2.2.1],
      (prefix_vec4_iff _ _).mpr (by dsimp; omega),
      by rw [Fin.sum_univ_four, Fin.sum_univ_four]; dsimp; omega⟩
  left_inv D := by
    obtain ⟨h0, h1, h2, hs⟩ := blueSteps_vec4_bounds D; ext i; fin_cases i <;> dsimp; omega
  right_inv _ := by ext <;> rfl
private lemma area_vec4_eq {k₀ k₁ k₂ k₃ : ℕ} (D : KDyckPath ![k₀, k₁, k₂, k₃]) :
    D.area = (k₀ - D.blueSteps 0) + (k₀ + k₁ - D.blueSteps 0 - D.blueSteps 1) +
      (k₀ + k₁ + k₂ - D.blueSteps 0 - D.blueSteps 1 - D.blueSteps 2) := by
  have ha : D.area = D.redRank 0 + D.redRank 1 + D.redRank 2 + D.redRank 3 := by
    rw [KDyckPath.area_def, Fin.sum_univ_four]
  have hz : D.redRank 0 = 0 := D.redRank_zero
  have h0 : D.redRank 1 + D.blueSteps 0 = D.redRank 0 + k₀ := by
    simpa using D.redRank_succ (by decide : 0 + 1 < 4)
  have h1 : D.redRank 2 + D.blueSteps 1 = D.redRank 1 + k₁ := by
    simpa using D.redRank_succ (by decide : 1 + 1 < 4)
  have h2 : D.redRank 3 + D.blueSteps 2 = D.redRank 2 + k₂ := by
    simpa using D.redRank_succ (by decide : 2 + 1 < 4)
  obtain ⟨hb0, hb1, hb2, _⟩ := blueSteps_vec4_bounds D; omega
private lemma sum_fin_eq_list_range :
    ∀ (n : ℕ) (g : ℕ → ℕ), (∑ i : Fin n, g i.1) = ((List.range n).map g).sum
  | 0, _ => rfl
  | n + 1, g => by
    rw [Fin.sum_univ_castSucc, List.range_succ, List.map_append, List.sum_append]
    simp [Fin.val_castSucc, sum_fin_eq_list_range n g]
private lemma ite_eq_cond_decide {α : Type*} (p : Prop) [Decidable p] (x y : α) :
    (if p then x else y) = cond (decide p) x y := by by_cases hp : p <;> simp [hp]
private def activeCard4 (u₀ u₁ u₂ u₃ i : ℕ) : ℕ :=
  cond (decide (0 ≤ i ∧ 0 < u₀)) 1 0 + cond (decide (1 ≤ i ∧ 0 < u₁)) 1 0 +
    cond (decide (2 ≤ i ∧ 0 < u₂)) 1 0 + cond (decide (3 ≤ i ∧ 0 < u₃)) 1 0
private def bounceFast4 : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → ℕ
  | 0, _, _, _, _, _ => 0
  | _ + 1, _, _, _, _, [] => 0
  | fuel + 1, u₀, u₁, u₂, u₃, i :: rest =>
    let c := activeCard4 u₀ u₁ u₂ u₃ i
    let v₀ := cond (decide (0 ≤ i ∧ 0 < u₀)) (u₀ - 1) u₀
    let v₁ := cond (decide (1 ≤ i ∧ 0 < u₁)) (u₁ - 1) u₁
    let v₂ := cond (decide (2 ≤ i ∧ 0 < u₂)) (u₂ - 1) u₂
    let v₃ := cond (decide (3 ≤ i ∧ 0 < u₃)) (u₃ - 1) u₃
    cond (decide (0 < c)) ((3 - i) + bounceFast4 fuel v₀ v₁ v₂ v₃ ((i :: rest).drop c)) 0
private lemma card_active_vec4_eq (u₀ u₁ u₂ u₃ : ℕ) (i : Fin 4) :
    (Finset.univ.filter (fun j : Fin 4 ↦ j ≤ i ∧ 0 < (![u₀, u₁, u₂, u₃] : Fin 4 → ℕ) j)).card =
      activeCard4 u₀ u₁ u₂ u₃ i.1 := by
  rw [Finset.card_filter, Fin.sum_univ_four]
  simp only [Fin.le_def, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Nat.succ_eq_add_one, Nat.reduceAdd,
    ite_eq_cond_decide]; rfl

private lemma step_vec4_eq (u₀ u₁ u₂ u₃ : ℕ) (i : Fin 4) :
    (fun j : Fin 4 ↦
      if j ≤ i ∧ 0 < (![u₀, u₁, u₂, u₃] : Fin 4 → ℕ) j then
        (![u₀, u₁, u₂, u₃] : Fin 4 → ℕ) j - 1
      else (![u₀, u₁, u₂, u₃] : Fin 4 → ℕ) j) =
    ![cond (decide (0 ≤ i.1 ∧ 0 < u₀)) (u₀ - 1) u₀,
      cond (decide (1 ≤ i.1 ∧ 0 < u₁)) (u₁ - 1) u₁,
      cond (decide (2 ≤ i.1 ∧ 0 < u₂)) (u₂ - 1) u₂,
      cond (decide (3 ≤ i.1 ∧ 0 < u₃)) (u₃ - 1) u₃] := by
  ext j; rw [ite_eq_cond_decide]
  fin_cases j <;> rfl

private lemma bounceAux_vec4_eq_fast :
    ∀ (fuel u₀ u₁ u₂ u₃ : ℕ) (l : List (Fin 4)),
      l.length ≤ fuel → IsBounceState ![u₀, u₁, u₂, u₃] l →
      bounceAux ![u₀, u₁, u₂, u₃] l = bounceFast4 fuel u₀ u₁ u₂ u₃ (l.map Fin.val)
  | 0, _, _, _, _, l, hlen, _ => by
    have hl : l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hl; exact bounceAux_nil _
  | _ + 1, _, _, _, _, [], _, _ => bounceAux_nil _
  | fuel + 1, u₀, u₁, u₂, u₃, i :: rest, hlen, hbs => by
    have hpos := hbs.card_active_pos
    have hstep := hbs.step; dsimp only at hstep
    rw [bounceAux_cons_of_isBounceState hbs, card_active_vec4_eq, step_vec4_eq]
    rw [card_active_vec4_eq] at hpos hstep; rw [step_vec4_eq] at hstep
    have hdrop_len : ((i :: rest).drop (activeCard4 u₀ u₁ u₂ u₃ i.1)).length ≤ fuel := by
      simp only [List.length_drop, List.length_cons] at hlen ⊢; omega
    simp only [List.map_cons, bounceFast4, decide_eq_true hpos, Bool.cond_true]
    rw [← List.map_cons, ← List.map_drop]
    congr 1; exact bounceAux_vec4_eq_fast fuel _ _ _ _ _ hdrop_len hstep

private lemma map_val_blueCols_vec4_eq {k₀ k₁ k₂ k₃ : ℕ} (D : KDyckPath ![k₀, k₁, k₂, k₃]) :
    D.blueCols.map Fin.val =
      List.replicate (D.blueSteps 0) 0 ++ List.replicate (D.blueSteps 1) 1 ++
        List.replicate (D.blueSteps 2) 2 ++ List.replicate (D.blueSteps 3) 3 := by
  have hfr : List.finRange 4 = [0, 1, 2, 3] := by decide
  rw [KDyckPath.blueCols_def, hfr]; simp [List.map_append, List.map_replicate, List.append_assoc]

private lemma bounce_vec4_eq {k₀ k₁ k₂ k₃ : ℕ} (D : KDyckPath ![k₀, k₁, k₂, k₃]) :
    D.bounce =
      bounceFast4 (k₀ + k₁ + k₂ + k₃) k₀ k₁ k₂ k₃
        (List.replicate (D.blueSteps 0) 0 ++ List.replicate (D.blueSteps 1) 1 ++
          List.replicate (D.blueSteps 2) 2 ++ List.replicate (D.blueSteps 3) 3) := by
  have hbs := D.isBounceState_blueCols
  have hlen : D.blueCols.length ≤ k₀ + k₁ + k₂ + k₃ := by
    have hm := congrArg List.length (map_val_blueCols_vec4_eq D)
    simp only [List.length_map, List.length_append, List.length_replicate] at hm
    obtain ⟨_, _, _, hs⟩ := blueSteps_vec4_bounds D; omega
  rw [KDyckPath.bounce_def, bounceAux_vec4_eq_fast _ _ _ _ _ _ hlen hbs, map_val_blueCols_vec4_eq]

private lemma sum_fin_prod3_eq_list_range (n₀ n₁ n₂ : ℕ) (F : ℕ → ℕ → ℕ → ℕ) :
    (∑ abc : Fin n₀ × Fin n₁ × Fin n₂, F abc.1.1 abc.2.1.1 abc.2.2.1) =
      ((List.range n₀).map fun a ↦
        ((List.range n₁).map fun b ↦
          ((List.range n₂).map fun c ↦ F a b c).sum).sum).sum := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have h₂ (a b : ℕ) :
      (∑ c : Fin n₂, F a b c.1) = ((List.range n₂).map fun c ↦ F a b c).sum :=
    sum_fin_eq_list_range n₂ (fun c ↦ F a b c)
  have h₁ (a : ℕ) :
      (∑ b : Fin n₁, ((List.range n₂).map fun c ↦ F a b.1 c).sum) =
        ((List.range n₁).map fun b ↦ ((List.range n₂).map fun c ↦ F a b c).sum).sum :=
    sum_fin_eq_list_range n₁ (fun b ↦ ((List.range n₂).map fun c ↦ F a b c).sum)
  simp_rw [h₂, h₁]
  exact sum_fin_eq_list_range n₀
    (fun a ↦ ((List.range n₁).map fun b ↦ ((List.range n₂).map fun c ↦ F a b c).sum).sum)

private def countValidTriples4 (k₀ k₁ k₂ : ℕ) : ℕ :=
  ((List.range (k₀ + 1)).map fun a ↦
    ((List.range (k₀ + k₁ + 1)).map fun b ↦
      ((List.range (k₀ + k₁ + k₂ + 1)).map fun c ↦
        cond (decide (a + b ≤ k₀ + k₁ ∧ a + b + c ≤ k₀ + k₁ + k₂)) 1 0).sum).sum).sum

private lemma card_validTriples4_eq (k₀ k₁ k₂ : ℕ) :
    (validTriples4 k₀ k₁ k₂).card = countValidTriples4 k₀ k₁ k₂ := by
  rw [validTriples4, Finset.card_filter]
  simp only [ite_eq_cond_decide]
  exact sum_fin_prod3_eq_list_range (k₀ + 1) (k₀ + k₁ + 1) (k₀ + k₁ + k₂ + 1)
    (fun a b c ↦ cond (decide (a + b ≤ k₀ + k₁ ∧ a + b + c ≤ k₀ + k₁ + k₂)) 1 0)

private def qtTerm4 (k₀ k₁ k₂ k₃ q t a b c : ℕ) : ℕ :=
  cond (decide (a + b ≤ k₀ + k₁ ∧ a + b + c ≤ k₀ + k₁ + k₂))
    (let d := k₀ + k₁ + k₂ + k₃ - a - b - c
     let ar := (k₀ - a) + (k₀ + k₁ - a - b) + (k₀ + k₁ + k₂ - a - b - c)
     let bo := bounceFast4 (k₀ + k₁ + k₂ + k₃) k₀ k₁ k₂ k₃
       (List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 2 ++ List.replicate d 3)
     q ^ ar * t ^ bo)
    0
private def qtCatalanVecFast4 (k₀ k₁ k₂ k₃ q t : ℕ) : ℕ :=
  ((List.range (k₀ + 1)).map fun a ↦
    ((List.range (k₀ + k₁ + 1)).map fun b ↦
      ((List.range (k₀ + k₁ + k₂ + 1)).map (qtTerm4 k₀ k₁ k₂ k₃ q t a b)).sum).sum).sum
private lemma qtCatalanVec_four_eq_fast (k₀ k₁ k₂ k₃ q t : ℕ) :
    qtCatalanVec ![k₀, k₁, k₂, k₃] q t = qtCatalanVecFast4 k₀ k₁ k₂ k₃ q t := by
  rw [qtCatalanVec_def, ← Equiv.sum_comp (kDyckPathEquivValidTriples4 k₀ k₁ k₂ k₃).symm,
    Finset.univ_eq_attach]
  have hbody :
      (∑ y ∈ (validTriples4 k₀ k₁ k₂).attach,
        q ^ ((kDyckPathEquivValidTriples4 k₀ k₁ k₂ k₃).symm y).area *
          t ^ ((kDyckPathEquivValidTriples4 k₀ k₁ k₂ k₃).symm y).bounce) =
      ∑ abc ∈ validTriples4 k₀ k₁ k₂,
        let a := abc.1.1; let b := abc.2.1.1; let c := abc.2.2.1
        let d := k₀ + k₁ + k₂ + k₃ - a - b - c
        let ar := (k₀ - a) + (k₀ + k₁ - a - b) + (k₀ + k₁ + k₂ - a - b - c)
        let bo := bounceFast4 (k₀ + k₁ + k₂ + k₃) k₀ k₁ k₂ k₃
          (List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 2 ++ List.replicate d 3)
        q ^ ar * t ^ bo := by
    rw [← Finset.sum_attach (validTriples4 k₀ k₁ k₂)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    let D := (kDyckPathEquivValidTriples4 k₀ k₁ k₂ k₃).symm y
    have h0 : D.blueSteps 0 = y.1.1.1 := rfl
    have h1 : D.blueSteps 1 = y.1.2.1.1 := rfl
    have h2 : D.blueSteps 2 = y.1.2.2.1 := rfl
    have h3 : D.blueSteps 3 = k₀ + k₁ + k₂ + k₃ - y.1.1.1 - y.1.2.1.1 - y.1.2.2.1 := rfl
    change q ^ D.area * t ^ D.bounce = _
    rw [area_vec4_eq D, bounce_vec4_eq D, h0, h1, h2, h3]
  rw [hbody, validTriples4, Finset.sum_filter]; simp only [ite_eq_cond_decide]
  exact sum_fin_prod3_eq_list_range (k₀ + 1) (k₀ + k₁ + 1) (k₀ + k₁ + k₂ + 1)
    (qtTerm4 k₀ k₁ k₂ k₃ q t)

/-! ### Classical Catalan ($k = 1, n = 4$) and Higher Fuss--Catalan ($k = 2, n = 4$) Benchmarks -/

/-- The type `KDyckPath ![1, 1, 1, 1]` of uniform $1^4$-Dyck paths has cardinality $14$, recovering
the fourth classical Catalan number $C_4 = \frac{1}{5}\binom{8}{4} = 14$. -/
theorem card_kDyckPath_ones_four : Fintype.card (KDyckPath ![1, 1, 1, 1]) = 14 := by
  rw [Fintype.card_congr ((blueStepsEquiv4 1).trans (blueSteps4SubEquiv 1)), Fintype.card_coe,
    card_validTriples4_eq]
  rfl

/-- Evaluating the uniform $q,t$-Catalan polynomial $C_{1^4}(q, t)$ at $(q, t) = (1, 1)$ yields
$14$. -/
theorem qtCatalanUnif_four_one_eq : qtCatalanUnif 4 1 (1 : ℕ) 1 = 14 := by
  have hvec : (fun _ : Fin 4 ↦ (1 : ℕ)) = ![1, 1, 1, 1] := by ext i; fin_cases i <;> rfl
  rw [qtCatalanUnif_def, hvec, qtCatalanVec_def]
  simp [card_kDyckPath_ones_four]

/-- The type `KDyckPath ![2, 2, 2, 2]` of uniform $2^4$-Dyck paths has cardinality $55$, recovering
the Fuss--Catalan number $\frac{1}{2 \cdot 4 + 1}\binom{3 \cdot 4}{4} = 55$. -/
theorem card_kDyckPath_twos_four : Fintype.card (KDyckPath ![2, 2, 2, 2]) = 55 := by
  rw [Fintype.card_congr ((blueStepsEquiv4 2).trans (blueSteps4SubEquiv 2)), Fintype.card_coe,
    card_validTriples4_eq]
  rfl

/-- Evaluating the uniform $q,t$-Catalan polynomial $C_{2^4}(q, t)$ at $(q, t) = (1, 1)$ yields
$55$. -/
theorem qtCatalanUnif_four_two_eq : qtCatalanUnif 4 2 (1 : ℕ) 1 = 55 := by
  have hvec : (fun _ : Fin 4 ↦ (2 : ℕ)) = ![2, 2, 2, 2] := by ext i; fin_cases i <;> rfl
  rw [qtCatalanUnif_def, hvec, qtCatalanVec_def]
  simp [card_kDyckPath_twos_four]

/-- Explicit $2^4$-Dyck path with blue-step counts `![0, 0, 1, 7]`, exhibiting strictly positive
unequal `area` and `bounce` statistics on `KDyckPath ![2, 2, 2, 2]`. -/
def kDyckPathTwosFourWitness : KDyckPath ![2, 2, 2, 2] :=
  (blueStepsEquiv4 2).symm ⟨(0, 0, 1), by decide⟩

/-- Definitional constructor formula for `kDyckPathTwosFourWitness`. -/
theorem kDyckPathTwosFourWitness_def :
    kDyckPathTwosFourWitness = (blueStepsEquiv4 2).symm ⟨(0, 0, 1), by decide⟩ := rfl

@[simp, grind =] theorem kDyckPathTwosFourWitness_blueSteps :
    kDyckPathTwosFourWitness.blueSteps = ![0, 0, 1, 7] := rfl

/-- `kDyckPathTwosFourWitness` has area $11$. -/
theorem area_kDyckPathTwosFourWitness : kDyckPathTwosFourWitness.area = 11 := by
  apply Nat.cast_injective (R := ℤ)
  rw [area_four_eq, kDyckPathTwosFourWitness_blueSteps]
  decide

/-- `kDyckPathTwosFourWitness` has bounce $1$. -/
theorem bounce_kDyckPathTwosFourWitness : kDyckPathTwosFourWitness.bounce = 1 := by
  rw [bounce_vec4_eq, kDyckPathTwosFourWitness_blueSteps]
  decide

/-- `KDyckPath ![2, 2, 2, 2]` contains a path with strictly positive and unequal `area` and
`bounce` statistics (`area = 11`, `bounce = 1`). -/
theorem exists_kDyckPath_twos_four_pos_area_ne_bounce :
    ∃ D : KDyckPath ![2, 2, 2, 2], 0 < D.area ∧ 0 < D.bounce ∧ D.area ≠ D.bounce :=
  ⟨kDyckPathTwosFourWitness, by simp [area_kDyckPathTwosFourWitness],
    by simp [bounce_kDyckPathTwosFourWitness],
    by simp [area_kDyckPathTwosFourWitness, bounce_kDyckPathTwosFourWitness]⟩

/-! ### Subcase Inhabitation for $\varphi$ and $\psi$, and Length-$3$ Partition -/

private def path3 (a c e b d : ℕ) (h : b ≤ a ∧ d ≤ a - b + c) : KDyckPath ![a, c, e] :=
  (blueStepsEquiv3 a c e).symm ⟨(b, d), h⟩
private lemma path3_blueSteps_zero (a c e b d : ℕ) (h : b ≤ a ∧ d ≤ a - b + c) :
    (path3 a c e b d h).blueSteps 0 = b := rfl
private lemma path3_blueSteps_one (a c e b d : ℕ) (h : b ≤ a ∧ d ≤ a - b + c) :
    (path3 a c e b d h).blueSteps 1 = d := rfl
private lemma ceil_nat_div_two (d : ℕ) : ⌈(((d : ℤ) : ℚ) / 2)⌉ = ((d : ℤ) + 1) / 2 := by
  rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hq : ((((k + k : ℕ) : ℤ) : ℚ) / 2) = (k : ℚ) := by push_cast; ring
    rw [hq, Int.ceil_natCast]; omega
  · have hq : ((((2 * k + 1 : ℕ) : ℤ) : ℚ) / 2) = (1 : ℚ) / 2 + (k : ℤ) := by push_cast; ring
    have hc : ⌈(1 : ℚ) / 2⌉ = 1 :=
      Int.ceil_eq_iff.mpr ⟨by simp only [Int.cast_one, sub_self]; exact one_half_pos,
        by simp only [Int.cast_one]; exact half_le_self zero_le_one⟩
    rw [hq, Int.ceil_add_intCast, hc]; omega

/-- Branch `IsCaseL11` of `phiLe` is inhabited on `KDyckPath ![2, 4, 1]` by `(b, d) = (1, 2)`. -/
theorem exists_isCaseL11_241 :
    ∃ D : KDyckPath ![2, 4, 1], IsCaseL11 2 4 (D.blueSteps 0) (D.blueSteps 1) := by
  refine ⟨path3 2 4 1 1 2 (by decide), ?_⟩
  rw [path3_blueSteps_zero, path3_blueSteps_one, isCaseL11_iff]; decide

/-- Branch `IsCaseL12` of `phiLe` is inhabited on `KDyckPath ![2, 4, 1]` by `(b, d) = (1, 4)`. -/
theorem exists_isCaseL12_241 :
    ∃ D : KDyckPath ![2, 4, 1], IsCaseL12 2 4 (D.blueSteps 0) (D.blueSteps 1) := by
  refine ⟨path3 2 4 1 1 4 (by decide), ?_⟩
  rw [path3_blueSteps_zero, path3_blueSteps_one, isCaseL12_iff]; decide

/-- Branch `IsCaseL21` of `phiLe` is inhabited on `KDyckPath ![2, 4, 1]` by `(b, d) = (1, 1)`. -/
theorem exists_isCaseL21_241 :
    ∃ D : KDyckPath ![2, 4, 1], IsCaseL21 2 4 (D.blueSteps 0) (D.blueSteps 1) := by
  refine ⟨path3 2 4 1 1 1 (by decide), ?_⟩
  rw [path3_blueSteps_zero, path3_blueSteps_one, isCaseL21_iff, ceil_nat_div_two]; decide

/-- Whenever `2 * a ≤ c + 1`, no path in `KDyckPath ![a, c, e]` satisfies `IsCaseL22`, because
`0 ≤ d < 2 * (a - b)` forces `b + 1 ≤ a` and `2 * b + ⌈d / 2⌉ ≤ a + b ≤ 2 * a - 1 ≤ c`. -/
theorem not_exists_isCaseL22_of_two_mul_le_succ {a c e : ℕ} (h : 2 * a ≤ c + 1) :
    ¬ ∃ D : KDyckPath ![a, c, e], IsCaseL22 a c (D.blueSteps 0) (D.blueSteps 1) := by
  rintro ⟨D, hD⟩
  obtain ⟨hb0, _, _⟩ := D.blueSteps_three_bounds
  rw [isCaseL22_iff, ceil_nat_div_two] at hD; omega

/-- On `KDyckPath ![2, 4, 1]`, `2 * 2 ≤ 4 + 1`, so `IsCaseL22` is empty. -/
theorem not_exists_isCaseL22_241 :
    ¬ ∃ D : KDyckPath ![2, 4, 1], IsCaseL22 2 4 (D.blueSteps 0) (D.blueSteps 1) :=
  not_exists_isCaseL22_of_two_mul_le_succ (by decide)

/-- On the distinct-positive-step vector `![3, 4, 1]` (`3 < 4` and `2 * 3 > 4 + 1`), all four
classification branches `IsCaseL11`, `IsCaseL12`, `IsCaseL21`, `IsCaseL22` of `phiLe` are
simultaneously inhabited by paths in `KDyckPath ![3, 4, 1]`. -/
theorem exists_all_cases_phiLe_341 :
    (∃ D : KDyckPath ![3, 4, 1], IsCaseL11 3 4 (D.blueSteps 0) (D.blueSteps 1)) ∧
      (∃ D : KDyckPath ![3, 4, 1], IsCaseL12 3 4 (D.blueSteps 0) (D.blueSteps 1)) ∧
      (∃ D : KDyckPath ![3, 4, 1], IsCaseL21 3 4 (D.blueSteps 0) (D.blueSteps 1)) ∧
      (∃ D : KDyckPath ![3, 4, 1], IsCaseL22 3 4 (D.blueSteps 0) (D.blueSteps 1)) := by
  refine ⟨⟨path3 3 4 1 0 6 (by decide), ?_⟩, ⟨path3 3 4 1 1 5 (by decide), ?_⟩,
    ⟨path3 3 4 1 1 1 (by decide), ?_⟩, ⟨path3 3 4 1 2 1 (by decide), ?_⟩⟩
  · rw [path3_blueSteps_zero, path3_blueSteps_one, isCaseL11_iff]; decide
  · rw [path3_blueSteps_zero, path3_blueSteps_one, isCaseL12_iff]; decide
  · rw [path3_blueSteps_zero, path3_blueSteps_one, isCaseL21_iff, ceil_nat_div_two]; decide
  · rw [path3_blueSteps_zero, path3_blueSteps_one, isCaseL22_iff, ceil_nat_div_two]; decide

/-- Branch `IsCaseG11` of `psiGt` is inhabited on `KDyckPath ![4, 2, 1]` by `(b, d) = (0, 5)`. -/
theorem exists_isCaseG11_421 :
    ∃ D : KDyckPath ![4, 2, 1], IsCaseG11 4 2 (D.blueSteps 0) (D.blueSteps 1) := by
  refine ⟨path3 4 2 1 0 5 (by decide), ?_⟩
  rw [path3_blueSteps_zero, path3_blueSteps_one, isCaseG11_iff]; decide

/-- Branch `IsCaseG12` of `psiGt` is inhabited on `KDyckPath ![4, 2, 1]` by `(b, d) = (0, 4)`. -/
theorem exists_isCaseG12_421 :
    ∃ D : KDyckPath ![4, 2, 1], IsCaseG12 2 (D.blueSteps 0) (D.blueSteps 1) := by
  refine ⟨path3 4 2 1 0 4 (by decide), ?_⟩
  rw [path3_blueSteps_zero, path3_blueSteps_one, isCaseG12_iff]; decide

/-- Branch `IsCaseG21` of `psiGt` is inhabited on `KDyckPath ![4, 2, 1]` by `(b, d) = (2, 4)`. -/
theorem exists_isCaseG21_421 :
    ∃ D : KDyckPath ![4, 2, 1], IsCaseG21 4 2 (D.blueSteps 0) (D.blueSteps 1) := by
  refine ⟨path3 4 2 1 2 4 (by decide), ?_⟩
  rw [path3_blueSteps_zero, path3_blueSteps_one, isCaseG21_iff]; decide

/-- Branch `IsCaseG22` of `psiGt` is inhabited on `KDyckPath ![4, 2, 1]` by `(b, d) = (3, 2)`. -/
theorem exists_isCaseG22_421 :
    ∃ D : KDyckPath ![4, 2, 1], IsCaseG22 4 2 (D.blueSteps 0) (D.blueSteps 1) := by
  refine ⟨path3 4 2 1 3 2 (by decide), ?_⟩
  rw [path3_blueSteps_zero, path3_blueSteps_one, isCaseG22_iff]; decide

/-- Branch `IsCaseG31` of `psiGt` is inhabited on `KDyckPath ![4, 2, 1]` by `(b, d) = (0, 1)`. -/
theorem exists_isCaseG31_421 :
    ∃ D : KDyckPath ![4, 2, 1], IsCaseG31 4 2 (D.blueSteps 0) (D.blueSteps 1) := by
  refine ⟨path3 4 2 1 0 1 (by decide), ?_⟩
  rw [path3_blueSteps_zero, path3_blueSteps_one, isCaseG31_iff, ceil_nat_div_two]; decide

/-- Branch `IsCaseG32` of `psiGt` is inhabited on `KDyckPath ![4, 2, 1]` by `(b, d) = (1, 1)`. -/
theorem exists_isCaseG32_421 :
    ∃ D : KDyckPath ![4, 2, 1], IsCaseG32 4 2 (D.blueSteps 0) (D.blueSteps 1) := by
  refine ⟨path3 4 2 1 1 1 (by decide), ?_⟩
  rw [path3_blueSteps_zero, path3_blueSteps_one, isCaseG32_iff, ceil_nat_div_two]; decide

/-- All six classification branches `IsCaseG11`..`IsCaseG32` of `psiGt` ($c < a$) are
simultaneously inhabited on the positive-step vector `![4, 2, 1]`. -/
theorem exists_all_cases_psiGt_421 :
    (∃ D : KDyckPath ![4, 2, 1], IsCaseG11 4 2 (D.blueSteps 0) (D.blueSteps 1)) ∧
      (∃ D : KDyckPath ![4, 2, 1], IsCaseG12 2 (D.blueSteps 0) (D.blueSteps 1)) ∧
      (∃ D : KDyckPath ![4, 2, 1], IsCaseG21 4 2 (D.blueSteps 0) (D.blueSteps 1)) ∧
      (∃ D : KDyckPath ![4, 2, 1], IsCaseG22 4 2 (D.blueSteps 0) (D.blueSteps 1)) ∧
      (∃ D : KDyckPath ![4, 2, 1], IsCaseG31 4 2 (D.blueSteps 0) (D.blueSteps 1)) ∧
      (∃ D : KDyckPath ![4, 2, 1], IsCaseG32 4 2 (D.blueSteps 0) (D.blueSteps 1)) :=
  ⟨exists_isCaseG11_421, exists_isCaseG12_421, exists_isCaseG21_421,
    exists_isCaseG22_421, exists_isCaseG31_421, exists_isCaseG32_421⟩

/-- Non-degenerate integer partition $\lambda = (4, 2, 1)$ of $7$ into three distinct positive
parts. -/
def partition421 : Nat.Partition 7 := ⟨{4, 2, 1}, by simp, by decide⟩

/-- Definitional constructor formula for `partition421`. -/
theorem partition421_def : partition421 = ⟨{4, 2, 1}, by simp, by decide⟩ := rfl

@[simp, grind =] theorem partition421_parts : partition421.parts = {4, 2, 1} := rfl

/-- `partition421` has length $3$ (`parts.card = 3`). -/
@[grind =] theorem partition421_parts_card : partition421.parts.card = 3 := rfl

/-- The three positive parts `{4, 2, 1}` of `partition421` are pairwise distinct. -/
theorem partition421_parts_nodup : partition421.parts.Nodup := by decide

/-- The partition-indexed $q,t$-Catalan polynomial $C_{(4,2,1)}(q, t)$ is $q,t$-symmetric over any
commutative semiring `R`. -/
theorem qtCatalanPartition_421_symm {R : Type*} [CommSemiring R] (q t : R) :
    qtCatalanPartition partition421 q t = qtCatalanPartition partition421 t q := by
  rw [qtCatalanPartition_def, qtCatalanPartition_def]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hlen : c.1.length = 3 :=
    (composition_length_eq_parts_card c.2).trans partition421_parts_card
  let f : Fin 3 → ℕ := c.1.blocksFun ∘ finCongr hlen.symm
  have hf : f = ![f 0, f 1, f 2] := by ext i; fin_cases i <;> rfl
  rw [← qtCatalanVec_congr_finCongr hlen.symm c.1.blocksFun q t,
    ← qtCatalanVec_congr_finCongr hlen.symm c.1.blocksFun t q]
  change qtCatalanVec f q t = qtCatalanVec f t q
  rw [hf]
  exact qtCatalanVec_three_symm_bijective (f 0) (f 1) (f 2) q t

/-! ### Length-$4$ Ordered-Vector and Partition Asymmetry Counterexamples -/

/-- The non-uniform length-$4$ vector `![1, 2, 1, 1]` admits $23$ $\vec{k}$-Dyck paths. -/
theorem card_kDyckPath_1211 : Fintype.card (KDyckPath ![1, 2, 1, 1]) = 23 := by
  rw [Fintype.card_congr (kDyckPathEquivValidTriples4 1 2 1 1), Fintype.card_coe,
    card_validTriples4_eq]
  rfl

/-- Exact value $C_{(1,2,1,1)}(2, 3) = 24895$. -/
theorem qtCatalanVec_1211_two_three : qtCatalanVec ![1, 2, 1, 1] (2 : ℕ) 3 = 24895 := by
  rw [qtCatalanVec_four_eq_fast]; rfl

/-- Exact value $C_{(1,2,1,1)}(3, 2) = 25039$. -/
theorem qtCatalanVec_1211_three_two : qtCatalanVec ![1, 2, 1, 1] (3 : ℕ) 2 = 25039 := by
  rw [qtCatalanVec_four_eq_fast]; rfl

/-- The ordered length-$4$ $q,t$-Catalan polynomial $C_{(1,2,1,1)}(q, t)$ is not $q,t$-symmetric:
evaluating at $(q, t) = (2, 3)$ gives $24895 \ne 25039 = C_{(1,2,1,1)}(3, 2)$. -/
theorem qtCatalanVec_1211_not_symm :
    qtCatalanVec ![1, 2, 1, 1] (2 : ℕ) 3 ≠ qtCatalanVec ![1, 2, 1, 1] (3 : ℕ) 2 := by
  rw [qtCatalanVec_1211_two_three, qtCatalanVec_1211_three_two]; decide

/-- The universal bivariate polynomial `qtCatalanVecPoly ![1, 2, 1, 1]` in
`MvPolynomial (Fin 2) ℤ` is not invariant under swapping the indeterminates `X 0` and `X 1`. -/
theorem qtCatalanVecPoly_1211_not_symm :
    qtCatalanVecPoly ![1, 2, 1, 1] ≠
      qtCatalanVec ![1, 2, 1, 1] (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ)
        (MvPolynomial.X 0) := by
  intro h; rw [qtCatalanVecPoly_def] at h
  exact qtCatalanVec_1211_not_symm (qtCatalanVec_symm_of_poly h 2 3)

/-- Length-$4$ integer partition $\lambda = (3, 1, 1, 1)$ of $6$. -/
def partition3111 : Nat.Partition 6 := ⟨{3, 1, 1, 1}, by simp, by decide⟩

/-- Definitional constructor formula for `partition3111`. -/
theorem partition3111_def : partition3111 = ⟨{3, 1, 1, 1}, by simp, by decide⟩ := rfl

@[simp, grind =] theorem partition3111_parts : partition3111.parts = {3, 1, 1, 1} := rfl

/-- `partition3111` has length $4$ (`parts.card = 4`). -/
@[grind =] theorem partition3111_parts_card : partition3111.parts.card = 4 := rfl

private def comp3111 : Composition 6 := ⟨[3, 1, 1, 1], by decide, by decide⟩
private def comp1311 : Composition 6 := ⟨[1, 3, 1, 1], by decide, by decide⟩
private def comp1131 : Composition 6 := ⟨[1, 1, 3, 1], by decide, by decide⟩
private def comp1113 : Composition 6 := ⟨[1, 1, 1, 3], by decide, by decide⟩

private lemma ofComposition_eq_partition3111_iff (c : Composition 6) :
    Nat.Partition.ofComposition 6 c = partition3111 ↔
      c = comp3111 ∨ c = comp1311 ∨ c = comp1131 ∨ c = comp1113 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hparts : (c.blocks : Multiset ℕ) = {3, 1, 1, 1} := by
      simpa [partition3111_parts] using congrArg Nat.Partition.parts h
    have hlen : c.blocks.length = 4 := by simpa using congrArg Multiset.card hparts
    have hmem : ∀ x ∈ c.blocks, x = 3 ∨ x = 1 := fun x hx ↦ by
      simpa [or_assoc] using (hparts ▸ Multiset.mem_coe.mpr hx : x ∈ ({3, 1, 1, 1} : Multiset ℕ))
    have hsum : c.blocks.sum = 6 := c.blocks_sum
    rcases hm : c.blocks with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | _⟩⟩⟩⟩
    all_goals simp [hm] at hlen
    have hx₀ := hmem x₀ (by simp [hm]); have hx₁ := hmem x₁ (by simp [hm])
    have hx₂ := hmem x₂ (by simp [hm]); have hx₃ := hmem x₃ (by simp [hm])
    rw [hm] at hsum
    rcases hx₀ with rfl | rfl <;> rcases hx₁ with rfl | rfl <;>
      rcases hx₂ with rfl | rfl <;> rcases hx₃ with rfl | rfl
    all_goals simp at hsum
    · exact Or.inl (Composition.ext hm)
    · exact Or.inr (Or.inl (Composition.ext hm))
    · exact Or.inr (Or.inr (Or.inl (Composition.ext hm)))
    · exact Or.inr (Or.inr (Or.inr (Composition.ext hm)))
  · rintro (rfl | rfl | rfl | rfl) <;>
      exact Nat.Partition.ext (by
        simp only [Nat.Partition.ofComposition_parts, partition3111_parts,
          comp3111, comp1311, comp1131, comp1113]; decide)

/-- Decomposition of $C_{(3,1,1,1)}(q, t)$ over its four inducing compositions `[3, 1, 1, 1]`,
`[1, 3, 1, 1]`, `[1, 1, 3, 1]`, and `[1, 1, 1, 3]`. -/
theorem qtCatalanPartition_3111_eq {R : Type*} [CommSemiring R] (q t : R) :
    qtCatalanPartition partition3111 q t =
      qtCatalanVec ![3, 1, 1, 1] q t + qtCatalanVec ![1, 3, 1, 1] q t +
        qtCatalanVec ![1, 1, 3, 1] q t + qtCatalanVec ![1, 1, 1, 3] q t := by
  let s₀ : { c : Composition 6 // Nat.Partition.ofComposition 6 c = partition3111 } :=
    ⟨comp3111, (ofComposition_eq_partition3111_iff comp3111).mpr (Or.inl rfl)⟩
  let s₁ : { c : Composition 6 // Nat.Partition.ofComposition 6 c = partition3111 } :=
    ⟨comp1311, (ofComposition_eq_partition3111_iff comp1311).mpr (Or.inr (Or.inl rfl))⟩
  let s₂ : { c : Composition 6 // Nat.Partition.ofComposition 6 c = partition3111 } :=
    ⟨comp1131, (ofComposition_eq_partition3111_iff comp1131).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
  let s₃ : { c : Composition 6 // Nat.Partition.ofComposition 6 c = partition3111 } :=
    ⟨comp1113, (ofComposition_eq_partition3111_iff comp1113).mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
  have huniv :
      (Finset.univ :
        Finset { c : Composition 6 // Nat.Partition.ofComposition 6 c = partition3111 }) =
      {s₀, s₁, s₂, s₃} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, true_iff]
    exact (ofComposition_eq_partition3111_iff x.1).mp x.2
  have hn0 : s₀ ∉ ({s₁, s₂, s₃} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Composition.ext_iff,
      s₀, s₁, s₂, s₃, comp3111, comp1311, comp1131, comp1113]; decide
  have hn1 : s₁ ∉ ({s₂, s₃} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Composition.ext_iff,
      s₁, s₂, s₃, comp1311, comp1131, comp1113]; decide
  have hn2 : s₂ ∉ ({s₃} : Finset _) := by
    simp only [Finset.mem_singleton, Subtype.ext_iff, Composition.ext_iff, s₂, s₃, comp1131,
      comp1113]; decide
  have hb0 : comp3111.blocksFun = ![3, 1, 1, 1] := by ext i; fin_cases i <;> rfl
  have hb1 : comp1311.blocksFun = ![1, 3, 1, 1] := by ext i; fin_cases i <;> rfl
  have hb2 : comp1131.blocksFun = ![1, 1, 3, 1] := by ext i; fin_cases i <;> rfl
  have hb3 : comp1113.blocksFun = ![1, 1, 1, 3] := by ext i; fin_cases i <;> rfl
  rw [qtCatalanPartition_def, huniv, Finset.sum_insert hn0, Finset.sum_insert hn1,
    Finset.sum_insert hn2, Finset.sum_singleton]
  dsimp only [s₀, s₁, s₂, s₃]; rw [hb0, hb1, hb2, hb3, ← add_assoc, ← add_assoc]; rfl

/-- Exact evaluation $C_{(3,1,1,1)}(2, 3) = 2448784$. -/
theorem qtCatalanPartition_3111_two_three :
    qtCatalanPartition partition3111 (2 : ℕ) 3 = 2448784 := by
  rw [qtCatalanPartition_3111_eq]; simp only [qtCatalanVec_four_eq_fast]; rfl

/-- Exact evaluation $C_{(3,1,1,1)}(3, 2) = 2447776$. -/
theorem qtCatalanPartition_3111_three_two :
    qtCatalanPartition partition3111 (3 : ℕ) 2 = 2447776 := by
  rw [qtCatalanPartition_3111_eq]; simp only [qtCatalanVec_four_eq_fast]; rfl

/-- For the length-$4$ partition $\lambda = (3, 1, 1, 1)$ of $6$,
$C_\lambda(2, 3) = 2448784 \ne 2447776 = C_\lambda(3, 2)$. -/
theorem qtCatalanPartition_3111_two_three_ne :
    qtCatalanPartition partition3111 (2 : ℕ) 3 ≠ qtCatalanPartition partition3111 (3 : ℕ) 2 := by
  rw [qtCatalanPartition_3111_two_three, qtCatalanPartition_3111_three_two]; decide

/-- Partition-indexed $q,t$-Catalan symmetry fails at length $4$: for $\lambda = (3, 1, 1, 1)$,
there exist $q, t \in \mathbb{N}$ with $C_\lambda(q, t) \ne C_\lambda(t, q)$. -/
theorem qtCatalanPartition_3111_not_symm :
    ∃ q t : ℕ, qtCatalanPartition partition3111 q t ≠ qtCatalanPartition partition3111 t q :=
  ⟨2, 3, qtCatalanPartition_3111_two_three_ne⟩

end Papers.arxiv_2104_04338
