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

public import Papers.arxiv_2103_02135.TwoCoreStaircase

/-!
# 2-Core / 2-Quotient Bijection on Integer Partitions

This module formalizes the part-doubling equivalence on partitions into even parts, the $2$-core
/ $2$-quotient bijection $\Phi$ on ordinary partitions, and the concrete verification
$\Phi(4 + 4 + 2 + 2 + 1) = (1, 2, 6 + 4)$ from Section 3 of *Combinatorial proofs of the
Ramanujan type congruences modulo 3* (`arXiv:2103.02135`) under standard Lean axioms:

1. **Part-doubling equivalence**: `twoScaleEquiv` identifies ordinary partitions of $m$ with
   partitions of $2 m$ into even parts, accompanied by `@[simp]` part formulas
   `twoScaleEquiv_apply_parts` and `twoScaleEquiv_symm_apply_parts`.
2. **2-core / 2-quotient bijection $\Phi$**: `twoCoreQuotientEquiv` builds $\Phi$ by composing
   `YoungDiagram.equivPartition`, `YoungDiagram.pCoreQuotientEquiv 2`, and `twoScaleEquiv`
   (mapping the $1$-runner to the first $2$-quotient component and the $0$-runner to the second
   $2$-quotient component), with `@[simp]` coordinate projections `twoCoreQuotientEquiv_fst_val`,
   `ofPartition_twoCoreQuotientEquiv_core`, `twoCoreQuotientEquiv_snd_fst_val`,
   `twoCoreQuotientEquiv_quot₁_parts`, and `twoCoreQuotientEquiv_quot₂_parts`.
3. **Concrete verification**: `twoCoreQuotient_example` verifies
   $\Phi(4 + 4 + 2 + 2 + 1) = (1, 2, 6 + 4)$.

## Main declarations

- `Papers.arxiv_2103_02135.twoScaleEquiv`,
  `Papers.arxiv_2103_02135.twoScaleEquiv_apply_parts`,
  `Papers.arxiv_2103_02135.twoScaleEquiv_symm_apply_parts`: part-doubling equivalence between
  ordinary partitions and partitions into even parts.
- `Papers.arxiv_2103_02135.twoCoreQuotientEquiv`,
  `Papers.arxiv_2103_02135.twoCoreQuotientEquiv_fst_val`,
  `Papers.arxiv_2103_02135.ofPartition_twoCoreQuotientEquiv_core`,
  `Papers.arxiv_2103_02135.twoCoreQuotientEquiv_snd_fst_val`,
  `Papers.arxiv_2103_02135.twoCoreQuotientEquiv_quot₁_parts`,
  `Papers.arxiv_2103_02135.twoCoreQuotientEquiv_quot₂_parts`: the $2$-core / $2$-quotient
  bijection $\Phi$ and its coordinate API.
- `Papers.arxiv_2103_02135.twoCoreQuotient_example`: explicit evaluation
  $\Phi(4 + 4 + 2 + 2 + 1) = (1, 2, 6 + 4)$.

## Source correspondence

Source file: `main.tex` (Section 3):
- Lines 433–453 (2-core / 2-quotient bijection $\Phi$): `twoScaleEquiv`, `twoCoreQuotientEquiv`.
- Lines 454–459 (concrete example $\Phi(4 + 4 + 2 + 2 + 1) = (1, 2, 6 + 4)$):
  `twoCoreQuotient_example`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_02135

/-! ### Part-doubling equivalence and the 2-core / 2-quotient bijection -/

/-- Canonical equivalence between ordinary partitions of $m$ and partitions of $2 m$ into even
parts, doubling each part $a \mapsto 2 a$ with inverse $a \mapsto a / 2$. -/
def twoScaleEquiv (m : ℕ) :
    Nat.Partition m ≃ { p : Nat.Partition (2 * m) // ∀ a ∈ p.parts, 2 ∣ a } where
  toFun q :=
    ⟨{ parts := q.parts.map (2 * ·)
       parts_pos := fun hx ↦ by
         obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
         exact Nat.mul_pos (by decide) (q.parts_pos ha)
       parts_sum := by
         rw [Multiset.sum_map_mul_left, Multiset.map_id', q.parts_sum] },
     fun a ha ↦ by
       obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha
       exact dvd_mul_right 2 b⟩
  invFun p :=
    { parts := p.1.parts.map (· / 2)
      parts_pos := fun hx ↦ by
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
        have hpos : 0 < a := p.1.parts_pos ha
        obtain ⟨k, hk⟩ := p.2 a ha
        omega
      parts_sum := by
        have h2 : 2 * (p.1.parts.map (· / 2)).sum = 2 * m := by
          rw [← Multiset.sum_map_mul_left]
          have hcongr : p.1.parts.map (fun x ↦ 2 * (x / 2)) = p.1.parts := by
            conv_rhs => rw [← Multiset.map_id' p.1.parts]
            exact Multiset.map_congr rfl fun a ha ↦ Nat.mul_div_cancel' (p.2 a ha)
          rw [hcongr, p.1.parts_sum]
        exact Nat.eq_of_mul_eq_mul_left (by decide) h2 }
  left_inv q := by
    refine Nat.Partition.ext ?_
    dsimp only
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id' q.parts]
    exact Multiset.map_congr rfl fun a _ ↦ Nat.mul_div_cancel_left a (by decide)
  right_inv p := by
    refine Subtype.ext (Nat.Partition.ext ?_)
    dsimp only
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id' p.1.parts]
    exact Multiset.map_congr rfl fun a ha ↦ Nat.mul_div_cancel' (p.2 a ha)

/-- Parts of the image under `twoScaleEquiv` are obtained by doubling every part. -/
@[simp, grind =]
theorem twoScaleEquiv_apply_parts (m : ℕ) (q : Nat.Partition m) :
    (twoScaleEquiv m q).1.parts = q.parts.map (2 * ·) := by rfl

/-- Parts of the inverse image under `twoScaleEquiv` are obtained by halving every part. -/
@[simp, grind =]
theorem twoScaleEquiv_symm_apply_parts (m : ℕ)
    (p : { p : Nat.Partition (2 * m) // ∀ a ∈ p.parts, 2 ∣ a }) :
    ((twoScaleEquiv m).symm p).parts = p.1.parts.map (· / 2) := by rfl

/-- **The 2-core / 2-quotient bijection $\Phi$**: every partition $p \vdash n$ corresponds
bijectively to a triple $(\lambda_{2c}, \lambda^{(1)}, \lambda^{(2)})$ consisting of a staircase
$2$-core partition $\lambda_{2c}$ and two partitions $\lambda^{(1)}, \lambda^{(2)}$ into even
parts whose sizes sum to $n$, with $\lambda^{(1)}$ arising from the $1$-runner and $\lambda^{(2)}$
from the $0$-runner of `YoungDiagram.pCoreQuotientEquiv 2`. -/
noncomputable def twoCoreQuotientEquiv (n : ℕ) :
    Nat.Partition n ≃
      (Σ c : Fin (n + 1),
        StaircasePartition c.1 ×
          Σ k : Fin (n - c.1 + 1),
            { p : Nat.Partition k.1 // ∀ a ∈ p.parts, 2 ∣ a } ×
            { p : Nat.Partition (n - c.1 - k.1) // ∀ a ∈ p.parts, 2 ∣ a }) :=
  let fin2Cases : ∀ r : Fin 2, r = 0 ∨ r = 1 := fun r ↦ by
    rcases r with ⟨_ | _ | _, hk⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · omega
  let e₁ : { μ : YoungDiagram // μ.card = n } ≃
      { x : { μ₀ : YoungDiagram // μ₀.IsCore 2 } × (YoungDiagram × YoungDiagram) //
        x.1.1.card + 2 * x.2.1.card + 2 * x.2.2.card = n } :=
    { toFun := fun μ ↦
        let pq := YoungDiagram.pCoreQuotientEquiv 2 (by decide) μ.1
        ⟨(pq.1, pq.2 1, pq.2 0), by
          have hw := YoungDiagram.card_eq_card_pCore_add_mul_sum_pQuotient 2 (by decide) μ.1
          rw [Fin.sum_univ_two, μ.2] at hw
          dsimp only [pq]
          omega⟩
      invFun := fun x ↦
        let ν : Fin 2 → YoungDiagram := fun r ↦ if r.1 = 0 then x.1.2.2 else x.1.2.1
        ⟨(YoungDiagram.pCoreQuotientEquiv 2 (by decide)).symm (x.1.1, ν), by
          have hw := YoungDiagram.card_eq_card_pCore_add_mul_sum_pQuotient 2 (by decide)
            ((YoungDiagram.pCoreQuotientEquiv 2 (by decide)).symm (x.1.1, ν))
          rw [Equiv.apply_symm_apply, Fin.sum_univ_two] at hw
          have hsum : (ν 0).card + (ν 1).card = x.1.2.2.card + x.1.2.1.card := rfl
          have hx := x.2
          dsimp only at hw hx
          omega⟩
      left_inv := fun μ ↦ Subtype.ext (by
        dsimp only
        conv_rhs => rw [← (YoungDiagram.pCoreQuotientEquiv 2 (by decide)).symm_apply_apply μ.1]
        congr 1
        refine Prod.ext rfl (funext fun r ↦ ?_)
        rcases fin2Cases r with rfl | rfl <;> rfl)
      right_inv := fun x ↦ Subtype.ext (by dsimp only; rw [Equiv.apply_symm_apply]; rfl) }
  let e₂ : { x : { μ₀ : YoungDiagram // μ₀.IsCore 2 } × (YoungDiagram × YoungDiagram) //
        x.1.1.card + 2 * x.2.1.card + 2 * x.2.2.card = n } ≃
      (Σ c : Fin (n + 1),
        { μ₀ : YoungDiagram // μ₀.IsCore 2 ∧ μ₀.card = c.1 } ×
          Σ k : Fin (n - c.1 + 1),
            { ν₁ : YoungDiagram // 2 * ν₁.card = k.1 } ×
            { ν₀ : YoungDiagram // 2 * ν₀.card = n - c.1 - k.1 }) :=
    { toFun := fun x ↦
        ⟨⟨x.1.1.1.card, by have := x.2; omega⟩, ⟨x.1.1.1, x.1.1.2, rfl⟩,
          ⟨2 * x.1.2.1.card, by have := x.2; dsimp only; omega⟩,
          ⟨x.1.2.1, rfl⟩, ⟨x.1.2.2, by have := x.2; dsimp only; omega⟩⟩
      invFun := fun y ↦
        ⟨(⟨y.2.1.1, y.2.1.2.1⟩, y.2.2.2.1.1, y.2.2.2.2.1), by
          have h1 := y.2.1.2.2; have h2 := y.2.2.2.1.2; have h3 := y.2.2.2.2.2
          have hc := Nat.lt_succ_iff.mp y.1.2; have hk := Nat.lt_succ_iff.mp y.2.2.1.2
          dsimp only; omega⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun y ↦ by
        rcases y with ⟨c, ⟨μ₀, hcore, hμ₀⟩, k, ⟨ν₁, hν₁⟩, ⟨ν₀, hν₀⟩⟩
        let F : Fin (n + 1) → Type := fun c ↦
          { μ₀ : YoungDiagram // μ₀.IsCore 2 ∧ μ₀.card = c.1 } ×
            Σ k : Fin (n - c.1 + 1),
              { ν₁ : YoungDiagram // 2 * ν₁.card = k.1 } ×
              { ν₀ : YoungDiagram // 2 * ν₀.card = n - c.1 - k.1 }
        have hext : ∀ {c₁ c₂ : Fin (n + 1)} (hc : c₁ = c₂)
            {a₁ : { μ₀ : YoungDiagram // μ₀.IsCore 2 ∧ μ₀.card = c₁.1 }}
            {a₂ : { μ₀ : YoungDiagram // μ₀.IsCore 2 ∧ μ₀.card = c₂.1 }}
            {b₁ : Σ k : Fin (n - c₁.1 + 1),
              { ν₁ : YoungDiagram // 2 * ν₁.card = k.1 } ×
              { ν₀ : YoungDiagram // 2 * ν₀.card = n - c₁.1 - k.1 }}
            {b₂ : Σ k : Fin (n - c₂.1 + 1),
              { ν₁ : YoungDiagram // 2 * ν₁.card = k.1 } ×
              { ν₀ : YoungDiagram // 2 * ν₀.card = n - c₂.1 - k.1 }},
            a₁.1 = a₂.1 → b₁.1.1 = b₂.1.1 → b₁.2.1.1 = b₂.2.1.1 → b₁.2.2.1 = b₂.2.2.1 →
            (@Sigma.mk _ F c₁ (a₁, b₁) = @Sigma.mk _ F c₂ (a₂, b₂)) := by
          intro c₁ c₂ hc
          subst hc
          intro a₁ a₂ b₁ b₂ ha hk hv₁ hv₂
          obtain ⟨k₁, v₁₁, v₁₂⟩ := b₁
          obtain ⟨k₂, v₂₁, v₂₂⟩ := b₂
          dsimp only at hk
          obtain rfl : k₁ = k₂ := Fin.ext hk
          congr 1
          exact Prod.ext (Subtype.ext ha)
            (congrArg (Sigma.mk k₁) (Prod.ext (Subtype.ext hv₁) (Subtype.ext hv₂)))
        exact hext (Fin.ext hμ₀) rfl hν₁ rfl rfl }
  let coreEquiv : ∀ c : ℕ, { μ₀ : YoungDiagram // μ₀.IsCore 2 ∧ μ₀.card = c } ≃
      StaircasePartition c := fun c ↦
    { toFun := fun μ₀ ↦
        ⟨μ₀.1.toPartition μ₀.2.2,
          ((youngDiagram_isCore_two_iff_exists_staircase μ₀.1).mp μ₀.2.1).imp
            fun m hm ↦ by rw [YoungDiagram.ofPartition_toPartition, hm]⟩
      invFun := fun p ↦
        ⟨YoungDiagram.ofPartition p.1,
          (youngDiagram_isCore_two_iff_exists_staircase _).mpr p.2,
          YoungDiagram.card_ofPartition p.1⟩
      left_inv := fun μ₀ ↦ Subtype.ext (YoungDiagram.ofPartition_toPartition μ₀.2.2)
      right_inv := fun _ ↦ Subtype.ext YoungDiagram.toPartition_ofPartition }
  let evenDiagEquiv : ∀ m : ℕ, { ν : YoungDiagram // 2 * ν.card = m } ≃
      { q : Nat.Partition m // ∀ a ∈ q.parts, 2 ∣ a } := fun m ↦
    { toFun := fun ν ↦
        let s := twoScaleEquiv ν.1.card (ν.1.toPartition rfl)
        ⟨⟨s.1.parts, s.1.parts_pos, s.1.parts_sum.trans ν.2⟩, s.2⟩
      invFun := fun q ↦
        let hdvd : 2 ∣ m := by rw [← q.1.parts_sum]; exact Multiset.dvd_sum q.2
        let q' : { p : Nat.Partition (2 * (m / 2)) // ∀ a ∈ p.parts, 2 ∣ a } :=
          ⟨⟨q.1.parts, q.1.parts_pos, q.1.parts_sum.trans (Nat.mul_div_cancel' hdvd).symm⟩, q.2⟩
        ⟨YoungDiagram.ofPartition ((twoScaleEquiv (m / 2)).symm q'), by
          rw [YoungDiagram.card_ofPartition]; exact Nat.mul_div_cancel' hdvd⟩
      left_inv := fun ν ↦ Subtype.ext (by
        dsimp only
        refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
        rw [YoungDiagram.rowLen_ofPartition, twoScaleEquiv_symm_apply_parts]
        dsimp only
        rw [twoScaleEquiv_apply_parts, Multiset.map_map]
        have hid : ((ν.1.toPartition rfl).parts.map ((· / 2) ∘ (2 * ·))) =
            (ν.1.toPartition rfl).parts := by
          conv_rhs => rw [← Multiset.map_id' (ν.1.toPartition rfl).parts]
          exact Multiset.map_congr rfl fun a _ ↦ by simp
        rw [hid, YoungDiagram.toPartition_parts, YoungDiagram.sort_coe_rowLens,
          YoungDiagram.getD_rowLens])
      right_inv := fun q ↦ Subtype.ext (Nat.Partition.ext (by
        dsimp only
        rw [twoScaleEquiv_apply_parts, YoungDiagram.toPartition_parts,
          YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq,
          twoScaleEquiv_symm_apply_parts, Multiset.map_map]
        conv_rhs => rw [← Multiset.map_id' q.1.parts]
        exact Multiset.map_congr rfl fun a ha ↦ Nat.mul_div_cancel' (q.2 a ha))) }
  let e₃ := Equiv.sigmaCongrRight fun c : Fin (n + 1) ↦
    Equiv.prodCongr (coreEquiv c.1)
      (Equiv.sigmaCongrRight fun k : Fin (n - c.1 + 1) ↦
        Equiv.prodCongr (evenDiagEquiv k.1) (evenDiagEquiv (n - c.1 - k.1)))
  (YoungDiagram.equivPartition.symm.trans e₁).trans (e₂.trans e₃)

/-- First coordinate (2-core size) of `twoCoreQuotientEquiv`. -/
@[simp, grind =]
theorem twoCoreQuotientEquiv_fst_val (n : ℕ) (p : Nat.Partition n) :
    (twoCoreQuotientEquiv n p).1.1 =
      (YoungDiagram.pCoreQuotientEquiv 2 (by decide) (YoungDiagram.ofPartition p)).1.1.card := by
  rfl

/-- Young diagram of the 2-core component produced by `twoCoreQuotientEquiv`. -/
@[simp, grind =]
theorem ofPartition_twoCoreQuotientEquiv_core (n : ℕ) (p : Nat.Partition n) :
    YoungDiagram.ofPartition (twoCoreQuotientEquiv n p).2.1.1 =
      (YoungDiagram.pCoreQuotientEquiv 2 (by decide) (YoungDiagram.ofPartition p)).1.1 := by
  exact YoungDiagram.ofPartition_toPartition rfl

/-- Size of the first 2-quotient component produced by `twoCoreQuotientEquiv`. -/
@[simp, grind =]
theorem twoCoreQuotientEquiv_snd_fst_val (n : ℕ) (p : Nat.Partition n) :
    (twoCoreQuotientEquiv n p).2.2.1.1 =
      2 * ((YoungDiagram.pCoreQuotientEquiv 2 (by decide) (YoungDiagram.ofPartition p)).2 1).card :=
  by rfl

/-- Parts of the first 2-quotient component produced by `twoCoreQuotientEquiv`. -/
@[simp, grind =]
theorem twoCoreQuotientEquiv_quot₁_parts (n : ℕ) (p : Nat.Partition n) :
    (twoCoreQuotientEquiv n p).2.2.2.1.1.parts =
      (((YoungDiagram.pCoreQuotientEquiv 2 (by decide) (YoungDiagram.ofPartition p)).2 1).rowLens :
        Multiset ℕ).map (2 * ·) := by rfl

/-- Parts of the second 2-quotient component produced by `twoCoreQuotientEquiv`. -/
@[simp, grind =]
theorem twoCoreQuotientEquiv_quot₂_parts (n : ℕ) (p : Nat.Partition n) :
    (twoCoreQuotientEquiv n p).2.2.2.2.1.parts =
      (((YoungDiagram.pCoreQuotientEquiv 2 (by decide) (YoungDiagram.ofPartition p)).2 0).rowLens :
        Multiset ℕ).map (2 * ·) := by rfl

/-! ### Explicit verification on $4 + 4 + 2 + 2 + 1$ -/

private theorem sort_ofSums_eq {n : ℕ} (l : List ℕ) (hl : (l : Multiset ℕ).sum = n)
    (hpos : ∀ a ∈ l, a ≠ 0) (hpair : l.Pairwise (· ≥ ·)) :
    (Nat.Partition.ofSums n (l : Multiset ℕ) hl).parts.sort (· ≥ ·) = l := by
  have hparts : (Nat.Partition.ofSums n (l : Multiset ℕ) hl).parts = (l : Multiset ℕ) := by
    rw [Nat.Partition.ofSums_parts, Multiset.filter_eq_self]
    intro a ha
    exact hpos a (Multiset.mem_coe.mp ha)
  rw [hparts, Multiset.coe_sort]
  exact List.mergeSort_eq_self _ hpair

private theorem intBetaNumber_example_p (i : ℕ) :
    (YoungDiagram.ofPartition (Nat.Partition.ofSums 13 [4, 4, 2, 2, 1] rfl)).intBetaNumber i =
      if i = 0 then 4 else if i = 1 then 3 else if i = 2 then 0
        else if i = 3 then -1 else if i = 4 then -3 else -(i : ℤ) := by
  have hsort :
      (Nat.Partition.ofSums 13 [4, 4, 2, 2, 1] rfl).parts.sort (· ≥ ·) = [4, 4, 2, 2, 1] :=
    sort_ofSums_eq [4, 4, 2, 2, 1] rfl (by decide) (by decide)
  rw [YoungDiagram.intBetaNumber_apply, YoungDiagram.rowLen_ofPartition, hsort]
  rcases i with _ | _ | _ | _ | _ | i <;>
    first | decide | (rw [List.getD_eq_default _ _ (by simp)]; simp)

private theorem intBetaNumber_example_q0 (i : ℕ) :
    (YoungDiagram.ofPartition (Nat.Partition.ofSums 5 [3, 2] rfl)).intBetaNumber i =
      if i = 0 then 3 else if i = 1 then 1 else -(i : ℤ) := by
  have hsort : (Nat.Partition.ofSums 5 [3, 2] rfl).parts.sort (· ≥ ·) = [3, 2] :=
    sort_ofSums_eq [3, 2] rfl (by decide) (by decide)
  rw [YoungDiagram.intBetaNumber_apply, YoungDiagram.rowLen_ofPartition, hsort]
  rcases i with _ | _ | i <;> first | decide | (rw [List.getD_eq_default _ _ (by simp)]; simp)

private theorem intBetaNumber_example_q1 (i : ℕ) :
    (YoungDiagram.ofPartition (Nat.Partition.ofSums 1 [1] rfl)).intBetaNumber i =
      if i = 0 then 1 else -(i : ℤ) := by
  have hsort : (Nat.Partition.ofSums 1 [1] rfl).parts.sort (· ≥ ·) = [1] :=
    sort_ofSums_eq [1] rfl (by decide) (by decide)
  rw [YoungDiagram.intBetaNumber_apply, YoungDiagram.rowLen_ofPartition, hsort]
  rcases i with _ | i <;> first | decide | (rw [List.getD_eq_default _ _ (by simp)]; simp)

private theorem intBetaNumber_staircase_one (i : ℕ) :
    (YoungDiagram.staircase 1).intBetaNumber i = if i = 0 then 1 else -(i : ℤ) := by
  rw [YoungDiagram.intBetaNumber_apply, YoungDiagram.staircase_def,
    YoungDiagram.rowLen_shiftedStaircase]
  rcases i with _ | i
  · simp
  · rw [ite_eq_right (by omega)]; simp

/-- Verification of the concrete example $\Phi(4 + 4 + 2 + 2 + 1) = (1, 2, 6 + 4)$: under
`twoCoreQuotientEquiv 13`, the partition $4 + 4 + 2 + 2 + 1 \vdash 13$ decomposes into the
$2$-core staircase partition $(1) \vdash 1$, first $2$-quotient $(2) \vdash 2$, and second
$2$-quotient $(6, 4) \vdash 10$. -/
theorem twoCoreQuotient_example :
    let p : Nat.Partition 13 := Nat.Partition.ofSums 13 [4, 4, 2, 2, 1] rfl
    let res := twoCoreQuotientEquiv 13 p
    res.1.1 = 1 ∧
      YoungDiagram.ofPartition res.2.1.1 = YoungDiagram.staircase 1 ∧
      res.2.1.1.parts = ([1] : Multiset ℕ) ∧
      res.2.2.1.1 = 2 ∧
      res.2.2.2.1.1.parts = ([2] : Multiset ℕ) ∧
      res.2.2.2.2.1.parts = ([6, 4] : Multiset ℕ) := by
  let p : Nat.Partition 13 := Nat.Partition.ofSums 13 [4, 4, 2, 2, 1] rfl
  let μ := YoungDiagram.ofPartition p
  let μ₀ : { d : YoungDiagram // d.IsCore 2 } :=
    ⟨YoungDiagram.staircase 1, youngDiagram_isCore_two_staircase 1⟩
  let ν₀ := YoungDiagram.ofPartition (Nat.Partition.ofSums 5 [3, 2] rfl)
  let ν₁ := YoungDiagram.ofPartition (Nat.Partition.ofSums 1 [1] rfl)
  let ν : Fin 2 → YoungDiagram := fun r ↦ if r.1 = 0 then ν₀ else ν₁
  have fin2 : ∀ r : Fin 2, r = 0 ∨ r = 1 := fun r ↦ by
    rcases r with ⟨_ | _ | _, hk⟩ <;> [exact Or.inl rfl; exact Or.inr rfl; omega]
  have hpq : YoungDiagram.pCoreQuotientEquiv 2 (by decide) μ = (μ₀, ν) := by
    rw [YoungDiagram.pCoreQuotientEquiv_eq_iff]
    refine ⟨fun r ↦ if r.1 = 0 then (-1 : ℤ) else 0, fun r ↦ ?_, fun r ↦ ?_⟩
    · rcases fin2 r with rfl | rfl
      · ext q
        rw [YoungDiagram.mem_abacusRunner_iff, YoungDiagram.mem_shiftedBetaSet_iff]
        dsimp only [μ, ν, ν₀, p]
        simp only [Fin.val_zero, Nat.cast_ofNat, Nat.cast_zero, add_zero, ite_true,
          intBetaNumber_example_p, intBetaNumber_example_q0]
        constructor
        · rintro ⟨i, hi⟩
          rcases i with _ | _ | _ | _ | _ | i
          · exact ⟨0, by omega⟩
          · omega
          · exact ⟨1, by omega⟩
          · omega
          · omega
          · refine ⟨(-q - 1).toNat, ?_⟩
            have hq : q ≤ -3 := by omega
            split_ifs <;> omega
        · rintro ⟨i, hi⟩
          rcases i with _ | _ | i
          · exact ⟨0, by omega⟩
          · exact ⟨2, by omega⟩
          · refine ⟨(2 * (-q)).toNat, ?_⟩
            have hq : q ≤ -3 := by omega
            split_ifs <;> omega
      · ext q
        rw [YoungDiagram.mem_abacusRunner_iff, YoungDiagram.mem_shiftedBetaSet_iff]
        dsimp only [μ, ν, ν₁, p]
        simp only [Fin.val_one, Nat.cast_ofNat, Nat.cast_one,
          ite_eq_right (by decide : (1 : ℕ) ≠ 0), add_zero,
          intBetaNumber_example_p, intBetaNumber_example_q1]
        constructor
        · rintro ⟨i, hi⟩
          rcases i with _ | _ | _ | _ | _ | i
          · omega
          · exact ⟨0, by omega⟩
          · omega
          · exact ⟨1, by omega⟩
          · exact ⟨2, by omega⟩
          · refine ⟨(-q).toNat, ?_⟩
            have hq : q ≤ -3 := by omega
            split_ifs <;> omega
        · rintro ⟨i, hi⟩
          rcases i with _ | _ | _ | i
          · exact ⟨1, by omega⟩
          · exact ⟨3, by omega⟩
          · exact ⟨4, by omega⟩
          · refine ⟨(2 * (-q) - 1).toNat, ?_⟩
            have hq : q ≤ -3 := by omega
            split_ifs <;> omega
    · rcases fin2 r with rfl | rfl
      · ext q
        rw [YoungDiagram.mem_abacusRunner_iff, YoungDiagram.shiftedBetaSet_bot, Set.mem_ofPred_eq]
        dsimp only [μ₀]
        simp only [Fin.val_zero, Nat.cast_ofNat, Nat.cast_zero, add_zero, ite_true,
          intBetaNumber_staircase_one]
        exact ⟨fun ⟨i, hi⟩ ↦ by rcases i with _ | i <;> omega,
          fun hq ↦ ⟨(2 * (-q)).toNat, by split_ifs <;> omega⟩⟩
      · ext q
        rw [YoungDiagram.mem_abacusRunner_iff, YoungDiagram.shiftedBetaSet_bot, Set.mem_ofPred_eq]
        dsimp only [μ₀]
        simp only [Fin.val_one, Nat.cast_ofNat, Nat.cast_one,
          ite_eq_right (by decide : (1 : ℕ) ≠ 0), intBetaNumber_staircase_one]
        refine ⟨fun ⟨i, hi⟩ ↦ by rcases i with _ | i <;> omega, fun hq ↦ ?_⟩
        rcases eq_or_lt_of_le hq with rfl | hlt
        · exact ⟨0, by decide⟩
        · exact ⟨(2 * (-q) - 1).toNat, by split_ifs <;> omega⟩
  have hrl0 : ν₀.rowLens = [3, 2] := by
    rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts]
    exact sort_ofSums_eq [3, 2] rfl (by decide) (by decide)
  have hrl1 : ν₁.rowLens = [1] := by
    rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts]
    exact sort_ofSums_eq [1] rfl (by decide) (by decide)
  have hdia : YoungDiagram.ofPartition (twoCoreQuotientEquiv 13 p).2.1.1 =
      YoungDiagram.staircase 1 := by
    rw [ofPartition_twoCoreQuotientEquiv_core, hpq]
  dsimp only
  refine ⟨?_, hdia, ?_, ?_, ?_, ?_⟩
  · rw [twoCoreQuotientEquiv_fst_val, hpq]; simp [μ₀]
  · have hst1 : YoungDiagram.staircase 1 = ν₁ := by
      refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
      rw [YoungDiagram.staircase_def, YoungDiagram.rowLen_shiftedStaircase,
        YoungDiagram.rowLen_ofPartition, sort_ofSums_eq (n := 1) [1] rfl (by decide) (by decide)]
      rcases i with _ | i
      · decide
      · rw [ite_eq_right (by omega), List.getD_eq_default _ _ (by simp)]
    rw [← Multiset.sort_eq (twoCoreQuotientEquiv 13 p).2.1.1.parts (· ≥ ·),
      ← YoungDiagram.rowLens_ofPartition_eq_sort_parts, hdia, hst1, hrl1]
  · rw [twoCoreQuotientEquiv_snd_fst_val, hpq]
    change 2 * ν₁.card = 2; rw [YoungDiagram.card_ofPartition]
  · rw [twoCoreQuotientEquiv_quot₁_parts, hpq]
    change (ν₁.rowLens : Multiset ℕ).map (2 * ·) = _; rw [hrl1]; simp
  · rw [twoCoreQuotientEquiv_quot₂_parts, hpq]
    change (ν₀.rowLens : Multiset ℕ).map (2 * ·) = _; rw [hrl0]; simp

end Papers.arxiv_2103_02135

end
