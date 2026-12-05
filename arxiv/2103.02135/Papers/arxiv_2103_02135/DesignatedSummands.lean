module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert X.J. Hao, "Combinatorial proofs of
   the Ramanujan type congruences modulo 3", arXiv:2103.02135, https://arxiv.org/abs/2103.02135,
   DOI: https://doi.org/10.1016/j.disc.2022.112809. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02135.DesignatedDefs
public import Papers.arxiv_2103_02135.VRRank

/-!
# Partitions with Designated Summands and Congruence Modulo 3 (`arXiv:2103.02135`)

Lean 4 (`v4.36.0-rc2`, `module` system) formalization under standard Lean axioms of Section 3 of
Robert X. J. Hao, *Combinatorial proofs of the Ramanujan type congruences modulo 3*, Discrete
Mathematics (2022), `arXiv:2103.02135` (`main.tex`).

## Main declarations

- **Bijection $\Lambda_{pd} : \mathcal{PD}^n \to V_{2,5}^n$**:
  `Papers.arxiv_2103_02135.pdNestedEquivVElement`,
  `Papers.arxiv_2103_02135.lambdaPdEquiv`, and coordinate projection lemmas.
- **Tail obstruction, orbits, congruence, and equidistribution**:
  `Papers.arxiv_2103_02135.v25Tail_sum_mod_three_ne_two`,
  `Papers.arxiv_2103_02135.pd_orbits_mod_three`,
  `Papers.arxiv_2103_02135.pd_congruence_mod_three`,
  `Papers.arxiv_2103_02135.pd_congruence_mod_three_mod`,
  `Papers.arxiv_2103_02135.pd_equidistribution_mod_three`.
- **Concrete verifications**:
  `Papers.arxiv_2103_02135.example88Partition`, `Papers.arxiv_2103_02135.pd_example_88`,
  `Papers.arxiv_2103_02135.partListsAux`, `Papers.arxiv_2103_02135.pd_card_five`,
  `Papers.arxiv_2103_02135.pd_nonvacuous_five`.

## Source correspondence

Corresponds to `main.tex`, Section 3 (and Equation `\eqref{pd-3}`):
- Lemma `\ref{Theta}` (`\Lambda_{pd} : \mathcal{PD}^n \to V_{2,5}^n`, lines 463–494):
  `lambdaPdEquiv`.
- Explicit $n = 88$ example (lines 495–518): `example88Partition`, `pd_example_88`.
- Congruence `\eqref{pd-3}` (lines 158, 527–538): `v25Tail_sum_mod_three_ne_two`,
  `pd_orbits_mod_three`, `pd_congruence_mod_three`, `pd_congruence_mod_three_mod`,
  `pd_equidistribution_mod_three`.
- Table `\ref{table-1}` at $n = 5$ (lines 539–571): `pd_card_five`, `pd_nonvacuous_five`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_02135

/-! ### The Bijection $\Lambda_{pd} : \mathcal{PD}^n \to V_{2,5}^n$ and Congruence Mod 3 -/

private theorem distinctMultThree_heq {w₁ w₂ : ℕ} (hw : w₁ = w₂)
    {a : DistinctMultThree w₁} {b : DistinctMultThree w₂}
    (hp : a.1.parts = b.1.parts) : HEq a b := by
  subst hw; exact heq_of_eq (Subtype.ext (Nat.Partition.ext hp))

private theorem pdNested_sigma_eq {n : ℕ}
    {k₁ k₂ : Fin (n + 1)} (hk : k₁.1 = k₂.1)
    {c₁ : Fin (k₁.1 + 1)} {c₂ : Fin (k₂.1 + 1)}
    {p4₁ : StaircasePartition c₁.1} {p4₂ : StaircasePartition c₂.1}
    {q1₁ : Fin (k₁.1 - c₁.1 + 1)} {q1₂ : Fin (k₂.1 - c₂.1 + 1)}
    {p1₁ : MultipleParts 2 q1₁.1} {p1₂ : MultipleParts 2 q1₂.1}
    {p2₁ : MultipleParts 2 (k₁.1 - c₁.1 - q1₁.1)}
    {p2₂ : MultipleParts 2 (k₂.1 - c₂.1 - q1₂.1)}
    {q3₁ : Fin (n - k₁.1 + 1)} {q3₂ : Fin (n - k₂.1 + 1)}
    {p3₁ : MultipleParts 2 q3₁.1} {p3₂ : MultipleParts 2 q3₂.1}
    {p5₁ : DistinctMultThree (n - k₁.1 - q3₁.1)}
    {p5₂ : DistinctMultThree (n - k₂.1 - q3₂.1)}
    (hc : c₁.1 = c₂.1) (hq1 : q1₁.1 = q1₂.1) (hq3 : q3₁.1 = q3₂.1)
    (hp4 : p4₁.1.parts = p4₂.1.parts) (hp1 : p1₁.1.parts = p1₂.1.parts)
    (hp2 : p2₁.1.parts = p2₂.1.parts) (hp3 : p3₁.1.parts = p3₂.1.parts)
    (hp5 : p5₁.1.parts = p5₂.1.parts) :
    (⟨k₁, (⟨c₁, (p4₁, ⟨q1₁, (p1₁, p2₁)⟩)⟩, ⟨q3₁, (p3₁, p5₁)⟩)⟩ :
      Σ k : Fin (n + 1),
        (Σ c : Fin (k.1 + 1), StaircasePartition c.1 ×
          Σ q₁ : Fin (k.1 - c.1 + 1),
            MultipleParts 2 q₁.1 × MultipleParts 2 (k.1 - c.1 - q₁.1)) ×
        (Σ q₃ : Fin (n - k.1 + 1),
          MultipleParts 2 q₃.1 × DistinctMultThree (n - k.1 - q₃.1))) =
      ⟨k₂, (⟨c₂, (p4₂, ⟨q1₂, (p1₂, p2₂)⟩)⟩, ⟨q3₂, (p3₂, p5₂)⟩)⟩ := by
  obtain rfl : k₁ = k₂ := Fin.ext hk; obtain rfl : c₁ = c₂ := Fin.ext hc
  obtain rfl : q1₁ = q1₂ := Fin.ext hq1; obtain rfl : q3₁ = q3₂ := Fin.ext hq3
  congr 1
  refine Prod.ext (congrArg (Sigma.mk c₁) (Prod.ext (Subtype.ext (Nat.Partition.ext hp4))
    (congrArg (Sigma.mk q1₁) (Prod.ext (MultipleParts.ext_parts hp1)
      (MultipleParts.ext_parts hp2)))))
    (congrArg (Sigma.mk q3₁) (Prod.ext (MultipleParts.ext_parts hp3)
      (Subtype.ext (Nat.Partition.ext hp5))))

/-- Reindexing equivalence assembling the nested image of `pdSplitEquiv`,
`twoCoreQuotientEquiv`, and `multGeTwoEquiv` into `VElement 2 2 V25Tail n`. -/
def pdNestedEquivVElement (n : ℕ) :
    (Σ k : Fin (n + 1),
      (Σ c : Fin (k.1 + 1), StaircasePartition c.1 ×
        Σ q₁ : Fin (k.1 - c.1 + 1),
          MultipleParts 2 q₁.1 × MultipleParts 2 (k.1 - c.1 - q₁.1)) ×
      (Σ q₃ : Fin (n - k.1 + 1),
        MultipleParts 2 q₃.1 × DistinctMultThree (n - k.1 - q₃.1))) ≃
      VElement 2 2 V25Tail n where
  toFun s :=
    let k := s.1.1; let c := s.2.1.1.1; let q₁ := s.2.1.2.2.1.1; let q₃ := s.2.2.1.1
    { headWeights := ![q₁, k - c - q₁, q₃]
      tailWeights := ![c, n - k - q₃]
      sum_weights := by
        have hk := Nat.lt_succ_iff.mp s.1.2; have hc := Nat.lt_succ_iff.mp s.2.1.1.2
        have hq1 := Nat.lt_succ_iff.mp s.2.1.2.2.1.2; have hq3 := Nat.lt_succ_iff.mp s.2.2.1.2
        simp only [Fin.sum_univ_three, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]; omega
      head | ⟨0, _⟩ => s.2.1.2.2.2.1 | ⟨1, _⟩ => s.2.1.2.2.2.2 | ⟨2, _⟩ => s.2.2.2.1
      tail | ⟨0, _⟩ => s.2.1.2.1 | ⟨1, _⟩ => s.2.2.2.2 }
  invFun v :=
    let w₁ := v.headWeights 0; let w₂ := v.headWeights 1; let w₃ := v.headWeights 2
    let w₄ := v.tailWeights 0; let w₅ := v.tailWeights 1; let kVal := w₁ + w₂ + w₄
    have hsum : kVal + w₃ + w₅ = n := by
      have hw := v.sum_weights; simp only [Fin.sum_univ_three, Fin.sum_univ_two] at hw
      dsimp only [kVal, w₁, w₂, w₃, w₄, w₅]; omega
    ⟨⟨kVal, by omega⟩,
      ⟨⟨w₄, by dsimp [kVal]; omega⟩, v.tail 0, ⟨w₁, by dsimp [kVal]; omega⟩, v.head 0,
        ⟨⟨(v.head 1).1.parts, (v.head 1).1.parts_pos,
          (v.head 1).1.parts_sum.trans (by dsimp [kVal]; omega)⟩, (v.head 1).2⟩⟩,
      ⟨⟨w₃, by dsimp [kVal]; omega⟩, v.head 2,
        ⟨⟨(v.tail 1).1.parts, (v.tail 1).1.parts_pos,
          (v.tail 1).1.parts_sum.trans (by dsimp [kVal]; omega)⟩, (v.tail 1).2⟩⟩⟩
  left_inv s := by
    rcases s with ⟨k, ⟨c, p4, q1, p1, p2⟩, ⟨q3, p3, p5⟩⟩
    have hc := Nat.lt_succ_iff.mp c.2; have hq1 := Nat.lt_succ_iff.mp q1.2
    refine pdNested_sigma_eq ?_ rfl rfl rfl rfl rfl rfl rfl rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; omega
  right_inv v := by
    refine VElement.eq_of_head_parts_eq (fun i ↦ ?_) ?_ ?_
    · rcases i with ⟨_ | _ | _ | _, hi⟩ <;> [rfl; rfl; rfl; omega]
    · funext i
      rcases (by omega : i.1 = 0 ∨ i.1 = 1) with h | h
      · obtain rfl : i = 0 := Fin.ext h; rfl
      · obtain rfl : i = 1 := Fin.ext h
        dsimp only; have hsum := v.sum_weights
        simp only [Fin.sum_univ_three, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one] at hsum ⊢; omega
    · refine Function.hfunext rfl fun i j hij ↦ ?_
      subst hij
      rcases (by omega : i.1 = 0 ∨ i.1 = 1) with h | h
      · obtain rfl : i = 0 := Fin.ext h; exact HEq.rfl
      · obtain rfl : i = 1 := Fin.ext h
        dsimp only; have hsum := v.sum_weights
        simp only [Fin.sum_univ_three, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one] at hsum ⊢
        exact distinctMultThree_heq (by omega) rfl

/-- The bijection $\Lambda_{pd} : \mathcal{PD}^n \to V_{2,5}^n$ combining $\Delta$, $\Phi$,
and $\Psi$. -/
noncomputable def lambdaPdEquiv (n : ℕ) :
    DesignatedPartition n ≃ VElement 2 2 V25Tail n :=
  ((pdSplitEquiv n).trans
    (Equiv.sigmaCongrRight fun k ↦
      Equiv.prodCongr (twoCoreQuotientEquiv k.1) (multGeTwoEquiv (n - k.1)))).trans
    (pdNestedEquivVElement n)

/-- First head coordinate $\lambda^{(1)}$ of `lambdaPdEquiv`. -/
@[simp, grind =]
theorem lambdaPdEquiv_head_zero_parts (n : ℕ) (x : DesignatedPartition n) :
    ((lambdaPdEquiv n x).head 0).1.parts =
      (twoCoreQuotientEquiv _ (pdSplitEquiv n x).2.1).2.2.2.1.1.parts := by rfl

/-- Second head coordinate $\lambda^{(2)}$ of `lambdaPdEquiv`. -/
@[simp, grind =]
theorem lambdaPdEquiv_head_one_parts (n : ℕ) (x : DesignatedPartition n) :
    ((lambdaPdEquiv n x).head 1).1.parts =
      (twoCoreQuotientEquiv _ (pdSplitEquiv n x).2.1).2.2.2.2.1.parts := by rfl

/-- Third head coordinate $\lambda^{(3)}$ of `lambdaPdEquiv`. -/
@[simp, grind =]
theorem lambdaPdEquiv_head_two_parts (n : ℕ) (x : DesignatedPartition n) :
    ((lambdaPdEquiv n x).head 2).1.parts =
      (multGeTwoEquiv _ (pdSplitEquiv n x).2.2).2.1.1.parts := by rfl

/-- First tail coordinate $\lambda^{(4)}$ of `lambdaPdEquiv`. -/
@[simp, grind =]
theorem lambdaPdEquiv_tail_zero_parts (n : ℕ) (x : DesignatedPartition n) :
    ((lambdaPdEquiv n x).tail 0).1.parts =
      (twoCoreQuotientEquiv _ (pdSplitEquiv n x).2.1).2.1.1.parts := by rfl

/-- Second tail coordinate $\lambda^{(5)}$ of `lambdaPdEquiv`. -/
@[simp, grind =]
theorem lambdaPdEquiv_tail_one_parts (n : ℕ) (x : DesignatedPartition n) :
    ((lambdaPdEquiv n x).tail 1).1.parts =
      (multGeTwoEquiv _ (pdSplitEquiv n x).2.2).2.2.1.parts := by rfl

/-- Every element of $V_{2,5}^N$ has total tail weight not congruent to `2` modulo `3`. -/
theorem v25Tail_sum_mod_three_ne_two (N : ℕ) (v : VElement 2 2 V25Tail N) :
    (∑ i : Fin 2, v.tailWeights i) % 3 ≠ 2 % 3 := by
  have h0 : v.tailWeights 0 % 3 ≠ 2 := mod_three_ne_two_of_staircasePartition (v.tail 0)
  have h1 : 3 ∣ v.tailWeights 1 := by
    rw [← (v.tail 1).1.parts_sum]; exact Multiset.dvd_sum (v.tail 1).2.2
  rw [Fin.sum_univ_two]; omega

/-- Orbit decomposition of $\mathcal{PD}^{3n+2}$ into `3`-element orbits with pairwise distinct
$V_R$-ranks modulo `3`. -/
theorem pd_orbits_mod_three (n : ℕ) :
    ∃ P : Finpartition (Finset.univ : Finset (DesignatedPartition (3 * n + 2))),
      ∃ T : DesignatedPartition (3 * n + 2) ≃ DesignatedPartition (3 * n + 2),
        (∀ x, T (T (T x)) = x) ∧
        P.parts.card = Fintype.card (DesignatedPartition (3 * n + 2)) / 3 ∧
        ∀ O ∈ P.parts, O.card = 3 ∧
          (O.image (fun x ↦ (vrRank (lambdaPdEquiv (3 * n + 2)) x : ZMod 3))).card = 3 ∧
          ∀ x ∈ O, O = {x, T x, T (T x)} :=
  hlw_zz_orbits (lambdaPdEquiv (3 * n + 2)) v25Tail_sum_mod_three_ne_two

/-- Ramanujan-type congruence $pd(3n+2) \equiv 0 \pmod{3}$ for partitions with designated
summands. -/
theorem pd_congruence_mod_three (n : ℕ) :
    3 ∣ Fintype.card (DesignatedPartition (3 * n + 2)) :=
  hlw_zz_congruence (lambdaPdEquiv (3 * n + 2)) v25Tail_sum_mod_three_ne_two

/-- Residue form of `pd_congruence_mod_three`:
`Fintype.card (DesignatedPartition (3 * n + 2)) % 3 = 0`. -/
theorem pd_congruence_mod_three_mod (n : ℕ) :
    Fintype.card (DesignatedPartition (3 * n + 2)) % 3 = 0 :=
  hlw_zz_congruence_mod (lambdaPdEquiv (3 * n + 2)) v25Tail_sum_mod_three_ne_two

/-- Equidistribution of the $V_R$-rank modulo `3` across $\mathcal{PD}^{3n+2}$. -/
theorem pd_equidistribution_mod_three (n : ℕ) (c : ZMod 3) :
    Fintype.card { x : DesignatedPartition (3 * n + 2) //
        (vrRank (lambdaPdEquiv (3 * n + 2)) x : ZMod 3) = c } =
      Fintype.card (DesignatedPartition (3 * n + 2)) / 3 :=
  hlw_zz_equidistribution (lambdaPdEquiv (3 * n + 2)) v25Tail_sum_mod_three_ne_two c

/-! ### Concrete Verifications ($n = 88$ Example and $n = 5$ Table) -/

private theorem mem_list_88 {d : ℕ}
    (hd : d ∈ ([20, 20, 20, 4, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1] : List ℕ)) :
    d = 20 ∨ d = 4 ∨ d = 2 ∨ d = 1 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem mem_list_beta88 {d : ℕ}
    (hd : d ∈ ([20, 20, 20, 4, 4, 1, 1, 1, 1, 1, 1, 1] : List ℕ)) :
    d = 20 ∨ d = 4 ∨ d = 1 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> decide

/-- The `n = 88` partition with designated summands
$20+20+20'+4+4'+4+4+2'+2+1^6+1'+1$. -/
def example88Partition : DesignatedPartition 88 where
  toPartition :=
    { parts := ([20, 20, 20, 4, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1] : Multiset ℕ)
      parts_pos := by decide
      parts_sum := by decide }
  tag d := if d = 20 then 2 else if d = 4 then 1 else if d = 1 then 6 else 0
  tag_lt d hd := by
    rcases mem_list_88 (Multiset.mem_coe.mp hd) with rfl | rfl | rfl | rfl <;> decide
  tag_eq_zero d hd := by
    split_ifs with h20 h4 h1
    · exfalso; apply hd; subst h20; decide
    · exfalso; apply hd; subst h4; decide
    · exfalso; apply hd; subst h1; decide
    · rfl

/-- Verification of $\Delta$, $\Psi$, and $\Lambda_{pd}$ on `example88Partition`:
$\Delta(\lambda) = (4+4+2+2+1,\, 20^3+4^2+1^7)$, $\Psi(\beta) = (8+2+2,\, 60+3)$, and
$\Lambda_{pd}(\lambda) = (2,\, 6+4,\, 8+2+2,\, 1,\, 60+3)$ with $V_R$-rank `-1`. -/
theorem pd_example_88 :
    let sp := pdSplitEquiv 88 example88Partition
    let lam := lambdaPdEquiv 88 example88Partition
    sp.1.1 = 13 ∧
      sp.2.1.parts = ([4, 4, 2, 2, 1] : Multiset ℕ) ∧
      sp.2.2.1.parts = ([20, 20, 20, 4, 4, 1, 1, 1, 1, 1, 1, 1] : Multiset ℕ) ∧
      (lam.head 0).1.parts = ([2] : Multiset ℕ) ∧
      (lam.head 1).1.parts = ([6, 4] : Multiset ℕ) ∧
      (lam.head 2).1.parts = ([8, 2, 2] : Multiset ℕ) ∧
      (lam.tail 0).1.parts = ([1] : Multiset ℕ) ∧
      (lam.tail 1).1.parts = ([60, 3] : Multiset ℕ) ∧
      vrRank (lambdaPdEquiv 88) example88Partition = -1 := by
  let α88 : Nat.Partition 13 := Nat.Partition.ofSums 13 [4, 4, 2, 2, 1] rfl
  let β88 : MultGeTwoPartition 75 :=
    ⟨{ parts := ([20, 20, 20, 4, 4, 1, 1, 1, 1, 1, 1, 1] : Multiset ℕ)
       parts_pos := by decide
       parts_sum := by decide },
     fun a ha ↦ by rcases mem_list_beta88 (Multiset.mem_coe.mp ha) with rfl | rfl | rfl <;> decide⟩
  have hα88_parts : α88.parts = ([4, 4, 2, 2, 1] : Multiset ℕ) := by decide
  have hβ88_parts : β88.1.parts = ([20, 20, 20, 4, 4, 1, 1, 1, 1, 1, 1, 1] : Multiset ℕ) := rfl
  have hsp_α : (pdSplitEquiv 88 example88Partition).2.1.parts = α88.parts := by
    ext d; rw [pdSplitEquiv_alpha_count, hα88_parts]
    by_cases hd : d = 20 ∨ d = 4 ∨ d = 2 ∨ d = 1
    · rcases hd with rfl | rfl | rfl | rfl <;> decide
    · have hnot : d ∉ example88Partition.toPartition.parts :=
        fun hm ↦ hd (mem_list_88 (Multiset.mem_coe.mp hm))
      have ha0 : (([4, 4, 2, 2, 1] : Multiset ℕ)).count d = 0 :=
        Multiset.count_eq_zero.mpr fun hm ↦ by
          simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl <;> exact hd (by decide)
      rw [example88Partition.tag_eq_zero d hnot, ite_eq_left rfl,
        Multiset.count_eq_zero.mpr hnot, ha0]
  have hsp_β : (pdSplitEquiv 88 example88Partition).2.2.1.parts = β88.1.parts := by
    ext d; rw [pdSplitEquiv_beta_count, hβ88_parts]
    by_cases hd : d = 20 ∨ d = 4 ∨ d = 2 ∨ d = 1
    · rcases hd with rfl | rfl | rfl | rfl <;> decide
    · have hnot : d ∉ example88Partition.toPartition.parts :=
        fun hm ↦ hd (mem_list_88 (Multiset.mem_coe.mp hm))
      have hb0 : (([20, 20, 20, 4, 4, 1, 1, 1, 1, 1, 1, 1] : Multiset ℕ)).count d = 0 :=
        Multiset.count_eq_zero.mpr fun hm ↦ by
          rcases mem_list_beta88 (Multiset.mem_coe.mp hm) with rfl | rfl | rfl <;>
            exact hd (by decide)
      rw [example88Partition.tag_eq_zero d hnot, ite_eq_left rfl, hb0]
  have hsp_k : (pdSplitEquiv 88 example88Partition).1.1 = 13 := by
    calc (pdSplitEquiv 88 example88Partition).1.1
        = (pdSplitEquiv 88 example88Partition).2.1.parts.sum :=
            (pdSplitEquiv 88 example88Partition).2.1.parts_sum.symm
      _ = α88.parts.sum := congrArg Multiset.sum hsp_α
      _ = 13 := α88.parts_sum
  have hsp_eq : pdSplitEquiv 88 example88Partition = ⟨⟨13, by decide⟩, (α88, β88)⟩ :=
    pdSplit_sigma_eq hsp_k hsp_α hsp_β
  have hβ_zero : ∀ d : ℕ, d ≠ 20 → d ≠ 4 → d ≠ 1 →
      (([20, 20, 20, 4, 4, 1, 1, 1, 1, 1, 1, 1] : Multiset ℕ)).count d = 0 := by
    intro d h20 h4 h1
    refine Multiset.count_eq_zero.mpr fun hm ↦ ?_
    rcases mem_list_beta88 (Multiset.mem_coe.mp hm) with h | h | h
    · exact h20 h
    · exact h4 h
    · exact h1 h
  have hψ3 : (multGeTwoEquiv 75 β88).2.1.1.parts = ([8, 2, 2] : Multiset ℕ) := by
    ext x
    by_cases hx : x = 8 ∨ x = 2
    · rcases hx with rfl | rfl
      · have hc := multGeTwoEquiv_head_count 75 β88 4
        rw [hβ88_parts] at hc; exact hc.trans (by decide)
      · have hc := multGeTwoEquiv_head_count 75 β88 1
        rw [hβ88_parts] at hc; exact hc.trans (by decide)
    · have hr : (([8, 2, 2] : Multiset ℕ)).count x = 0 := Multiset.count_eq_zero.mpr fun hm ↦ by
        simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl <;> exact hx (by decide)
      rw [hr]
      by_cases hdvd : 2 ∣ x
      · obtain ⟨d, rfl⟩ := hdvd
        have hc := multGeTwoEquiv_head_count 75 β88 d; rw [hβ88_parts] at hc
        by_cases h20 : d = 20
        · subst h20; exact hc.trans (by decide)
        · rw [hβ_zero d h20 (fun h ↦ hx (Or.inl (by omega)))
            (fun h ↦ hx (Or.inr (by omega)))] at hc
          exact hc.trans (by decide)
      · exact multGeTwoEquiv_head_count_of_not_dvd 75 β88 hdvd
  have hψ5 : (multGeTwoEquiv 75 β88).2.2.1.parts = ([60, 3] : Multiset ℕ) := by
    ext x
    by_cases hx : x = 60 ∨ x = 3
    · rcases hx with rfl | rfl
      · have hc := multGeTwoEquiv_tail_count 75 β88 20
        rw [hβ88_parts] at hc; exact hc.trans (by decide)
      · have hc := multGeTwoEquiv_tail_count 75 β88 1
        rw [hβ88_parts] at hc; exact hc.trans (by decide)
    · have hr : (([60, 3] : Multiset ℕ)).count x = 0 := Multiset.count_eq_zero.mpr fun hm ↦ by
        simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl <;> exact hx (by decide)
      rw [hr]
      by_cases hdvd : 3 ∣ x
      · obtain ⟨d, rfl⟩ := hdvd
        have hc := multGeTwoEquiv_tail_count 75 β88 d; rw [hβ88_parts] at hc
        by_cases h4 : d = 4
        · subst h4; exact hc.trans (by decide)
        · rw [hβ_zero d (fun h ↦ hx (Or.inl (by omega))) h4
            (fun h ↦ hx (Or.inr (by omega)))] at hc
          exact hc.trans (by decide)
      · exact multGeTwoEquiv_tail_count_of_not_dvd 75 β88 hdvd
  obtain ⟨_, _, h2c_parts, _, hq1_parts, hq2_parts⟩ := twoCoreQuotient_example
  have h0 : ((lambdaPdEquiv 88 example88Partition).head 0).1.parts = ([2] : Multiset ℕ) := by
    rw [lambdaPdEquiv_head_zero_parts, hsp_eq]; exact hq1_parts
  have h1 : ((lambdaPdEquiv 88 example88Partition).head 1).1.parts = ([6, 4] : Multiset ℕ) := by
    rw [lambdaPdEquiv_head_one_parts, hsp_eq]; exact hq2_parts
  have h2 : ((lambdaPdEquiv 88 example88Partition).head 2).1.parts = ([8, 2, 2] : Multiset ℕ) := by
    rw [lambdaPdEquiv_head_two_parts, hsp_eq]; exact hψ3
  have h4 : ((lambdaPdEquiv 88 example88Partition).tail 0).1.parts = ([1] : Multiset ℕ) := by
    rw [lambdaPdEquiv_tail_zero_parts, hsp_eq]; exact h2c_parts
  have h5 : ((lambdaPdEquiv 88 example88Partition).tail 1).1.parts = ([60, 3] : Multiset ℕ) := by
    rw [lambdaPdEquiv_tail_one_parts, hsp_eq]; exact hψ5
  have hrank : vrRank (lambdaPdEquiv 88) example88Partition = -1 := by
    rw [vrRank_def, vrRankOfVElement_def, h0, h1]; decide
  exact ⟨hsp_k, hsp_α.trans hα88_parts, hsp_β, h0, h1, h2, h4, h5, hrank⟩

/-- Auxiliary bounded recursion enumerating weakly decreasing lists of positive integers summing
to `n` with parts bounded by `m`. -/
def partListsAux : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => []
  | _ + 1, 0, _ => [[]]
  | _ + 1, _ + 1, 0 => []
  | fuel + 1, n + 1, m + 1 =>
      partListsAux fuel (n + 1) m ++
        if m ≤ n then (partListsAux fuel (n - m) (m + 1)).map (fun t ↦ (m + 1) :: t) else []

private theorem mem_partListsAux_iff {fuel n m : ℕ} (hfuel : n + m < fuel) (l : List ℕ) :
    l ∈ partListsAux fuel n m ↔ l.Pairwise (· ≥ ·) ∧ (∀ a ∈ l, 0 < a ∧ a ≤ m) ∧ l.sum = n := by
  induction fuel generalizing n m l with
  | zero => omega
  | succ fuel ih =>
    cases n with
    | zero =>
      dsimp only [partListsAux]; rw [List.mem_singleton]
      refine ⟨fun h ↦ by subst h; simp, fun ⟨_, hpos, hsum⟩ ↦ ?_⟩
      cases l with
      | nil => rfl
      | cons a t =>
        have ha := (hpos a (List.mem_cons_self ..)).1
        rw [List.sum_cons] at hsum; omega
    | succ k =>
      cases m with
      | zero =>
        dsimp only [partListsAux]; simp only [List.not_mem_nil, false_iff]
        rintro ⟨_, hbd, hsum⟩
        cases l with
        | nil => simp at hsum
        | cons a t => have ha := hbd a (List.mem_cons_self ..); omega
      | succ m =>
        rw [partListsAux, List.mem_append]
        constructor
        · rintro (hl | hl)
          · obtain ⟨hpw, hbd, hsum⟩ := (ih (by omega) l).mp hl
            exact ⟨hpw, fun a ha ↦ ⟨(hbd a ha).1, (hbd a ha).2.trans (Nat.le_succ m)⟩, hsum⟩
          · by_cases hmn : m ≤ k
            · rw [ite_eq_left hmn, List.mem_map] at hl
              obtain ⟨t, ht, rfl⟩ := hl
              obtain ⟨hpw, hbd, hsum⟩ := (ih (by omega) t).mp ht
              refine ⟨List.pairwise_cons.mpr ⟨fun a ha ↦ (hbd a ha).2, hpw⟩, fun a ha ↦ ?_, ?_⟩
              · rcases List.mem_cons.mp ha with rfl | ha
                · exact ⟨Nat.succ_pos m, le_rfl⟩
                · exact hbd a ha
              · rw [List.sum_cons, hsum]; omega
            · rw [ite_eq_right hmn] at hl; simp at hl
        · rintro ⟨hpw, hbd, hsum⟩
          cases l with
          | nil => simp at hsum
          | cons a t =>
            have ha := hbd a (List.mem_cons_self ..)
            obtain ⟨ht_le, hpw_t⟩ := List.pairwise_cons.mp hpw
            by_cases ham : a ≤ m
            · refine Or.inl ((ih (by omega) (a :: t)).mpr ⟨hpw, fun b hb ↦ ?_, hsum⟩)
              rcases List.mem_cons.mp hb with rfl | hb
              · exact ⟨ha.1, ham⟩
              · exact ⟨(hbd b (List.mem_cons_of_mem a hb)).1, (ht_le b hb).trans ham⟩
            · have ha_eq : a = m + 1 := by omega
              subst ha_eq
              have hmk : m ≤ k := by rw [List.sum_cons] at hsum; omega
              refine Or.inr ?_
              rw [ite_eq_left hmk, List.mem_map]
              exact ⟨t, (ih (by omega) t).mpr ⟨hpw_t, fun b hb ↦ hbd b (List.mem_cons_of_mem _ hb),
                by rw [List.sum_cons] at hsum; omega⟩, rfl⟩

private theorem nodup_partListsAux {fuel n m : ℕ} (hfuel : n + m < fuel) :
    (partListsAux fuel n m).Nodup := by
  induction fuel generalizing n m with
  | zero => omega
  | succ fuel ih =>
    cases n with
    | zero => simp [partListsAux]
    | succ k =>
      cases m with
      | zero => simp [partListsAux]
      | succ m =>
        rw [partListsAux, List.nodup_append]
        refine ⟨ih (by omega), ?_, ?_⟩
        · by_cases hmk : m ≤ k
          · rw [ite_eq_left hmk]; exact (ih (by omega)).map (fun _ _ h ↦ (List.cons.inj h).2)
          · rw [ite_eq_right hmk]; simp
        · intro l hl l' hl'
          by_cases hmk : m ≤ k
          · rw [ite_eq_left hmk, List.mem_map] at hl'
            obtain ⟨t, _, rfl⟩ := hl'
            intro heq; subst heq
            have hle := ((mem_partListsAux_iff (by omega) ((m + 1) :: t)).mp hl).2.1 (m + 1)
              (List.mem_cons_self ..)
            omega
          · rw [ite_eq_right hmk] at hl'; simp at hl'

private noncomputable def partitionEquivPartLists (n : ℕ) :
    Nat.Partition n ≃ { l : List ℕ // l ∈ partListsAux (2 * n + 1) n n } where
  toFun p :=
    ⟨p.parts.sort (· ≥ ·), (mem_partListsAux_iff (by omega) _).mpr
      ⟨Multiset.pairwise_sort p.parts (· ≥ ·),
       fun a ha ↦ ⟨p.parts_pos ((Multiset.mem_sort _).mp ha),
         Nat.Partition.le_of_mem_parts ((Multiset.mem_sort _).mp ha)⟩,
       by
         have hsum := congrArg Multiset.sum (Multiset.sort_eq p.parts (· ≥ ·))
         rw [Multiset.sum_coe] at hsum; exact hsum.trans p.parts_sum⟩⟩
  invFun l :=
    let hl := (mem_partListsAux_iff (by omega) l.1).mp l.2
    { parts := (l.1 : Multiset ℕ)
      parts_pos := fun ha ↦ (hl.2.1 _ (Multiset.mem_coe.mp ha)).1
      parts_sum := by simpa using hl.2.2 }
  left_inv p := Nat.Partition.ext (Multiset.sort_eq p.parts (· ≥ ·))
  right_inv l := Subtype.ext (by
    dsimp only; rw [Multiset.coe_sort]
    exact List.mergeSort_eq_self _ ((mem_partListsAux_iff (by omega) l.1).mp l.2).1)

private theorem card_list_subtype_eq_length {α : Type*} [DecidableEq α] (L : List α)
    (hL : L.Nodup) : Fintype.card { x : α // x ∈ L } = L.length := by
  let e : { x : α // x ∈ L } ≃ { x : α // x ∈ L.toFinset } :=
    { toFun := fun x ↦ ⟨x.1, List.mem_toFinset.mpr x.2⟩
      invFun := fun x ↦ ⟨x.1, List.mem_toFinset.mp x.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, List.toFinset_card_of_nodup hL]

private theorem card_partition_eq_partLists_length (n : ℕ) :
    Fintype.card (Nat.Partition n) = (partListsAux (2 * n + 1) n n).length := by
  rw [Fintype.card_congr (partitionEquivPartLists n),
    card_list_subtype_eq_length _ (nodup_partListsAux (by omega))]

private theorem card_multGeTwoPartition_eq_filter_length (n : ℕ) :
    Fintype.card (MultGeTwoPartition n) =
      ((partListsAux (2 * n + 1) n n).filter
        (fun l ↦ l.all (fun a ↦ decide (2 ≤ l.count a)))).length := by
  let L := (partListsAux (2 * n + 1) n n).filter
    (fun l ↦ l.all (fun a ↦ decide (2 ≤ l.count a)))
  let e : MultGeTwoPartition n ≃ { l : List ℕ // l ∈ L } :=
    { toFun := fun p ↦
        ⟨(partitionEquivPartLists n p.1).1, List.mem_filter.mpr ⟨(partitionEquivPartLists n p.1).2,
          List.all_eq_true.mpr fun a ha ↦ decide_eq_true (by
            have hm : a ∈ p.1.parts := (Multiset.mem_sort _).mp ha
            have hc : (p.1.parts.sort (· ≥ ·)).count a = p.1.parts.count a := by
              rw [← Multiset.coe_count, Multiset.sort_eq]
            have hval : (partitionEquivPartLists n p.1).1 = p.1.parts.sort (· ≥ ·) := rfl
            rw [hval, hc]; exact p.2 a hm)⟩⟩
      invFun := fun l ↦
        let hl := List.mem_filter.mp l.2
        ⟨(partitionEquivPartLists n).symm ⟨l.1, hl.1⟩, fun a ha ↦ by
          have hval : ((partitionEquivPartLists n).symm ⟨l.1, hl.1⟩).parts = (l.1 : Multiset ℕ) :=
            rfl
          rw [hval] at ha ⊢
          simpa [Multiset.coe_count] using
            of_decide_eq_true (List.all_eq_true.mp hl.2 a (Multiset.mem_coe.mp ha))⟩
      left_inv := fun p ↦ Subtype.ext ((partitionEquivPartLists n).left_inv p.1)
      right_inv := fun l ↦ Subtype.ext (by
        dsimp only
        exact congrArg Subtype.val
          ((partitionEquivPartLists n).apply_symm_apply ⟨l.1, (List.mem_filter.mp l.2).1⟩)) }
  rw [Fintype.card_congr e,
    card_list_subtype_eq_length _ ((nodup_partListsAux (by omega)).filter _)]

/-- Exact count of partitions of `5` with designated summands: $pd(5) = 15$. -/
theorem pd_card_five : Fintype.card (DesignatedPartition 5) = 15 := by
  rw [Fintype.card_congr (pdSplitEquiv 5), Fintype.card_sigma]
  simp only [Fintype.card_prod, card_partition_eq_partLists_length,
    card_multGeTwoPartition_eq_filter_length]
  decide

/-- Non-vacuous intended-domain witness at $n = 5$ ($3 \cdot 1 + 2$): $\mathcal{PD}^5$ is
nonempty with `15 = 5 * 3` elements, and each residue class of $r_V \pmod{3}$ has size `5`. -/
theorem pd_nonvacuous_five (c : ZMod 3) :
    0 < Fintype.card (DesignatedPartition 5) ∧
      Fintype.card (DesignatedPartition 5) = 5 * 3 ∧
      Fintype.card { x : DesignatedPartition 5 //
        (vrRank (lambdaPdEquiv 5) x : ZMod 3) = c } = 5 := by
  have h15 : Fintype.card (DesignatedPartition 5) = 15 := pd_card_five
  have heq := pd_equidistribution_mod_three 1 c
  rw [show 3 * 1 + 2 = 5 from rfl, h15] at heq
  refine ⟨by omega, by omega, heq⟩

end Papers.arxiv_2103_02135
