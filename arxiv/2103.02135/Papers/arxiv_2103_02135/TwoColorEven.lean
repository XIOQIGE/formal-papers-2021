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

public import PaperLib.Combinatorics.Enumerative.ColoredPartition
public import Papers.arxiv_2103_02135.TwoCoreQuotient
public import Papers.arxiv_2103_02135.VRRank

/-!
# Two-Color Partitions with Even Second Color and Congruence $a(3n + 2) \equiv 0 \pmod{3}$

Lean 4 (`v4.36.0-rc2`, `module` system) formalization under standard Lean axioms of Section 4 of
Robert X. J. Hao, *Combinatorial proofs of the Ramanujan type congruences modulo 3*, Discrete
Mathematics (2022), `arXiv:2103.02135` (`main.tex`).

## Main declarations

- **Carrier $\mathcal{A}^n$ and color splitting**:
  - `Papers.arxiv_2103_02135.TwoColorEvenPartition`: subtype of $2$-colored partitions in
    `Combinatorics.ColoredPartition (fun _ ↦ 2) n` (color `0` for $r$, color `1` for $b$) whose
    color-`1` parts are all even, inheriting `DecidableEq` and `Fintype`.
  - `Papers.arxiv_2103_02135.TwoColorEvenPartition.ext_parts`,
    `Papers.arxiv_2103_02135.twoColorSplitEquiv`,
    `Papers.arxiv_2103_02135.twoColorSplitEquiv_fst_val`,
    `Papers.arxiv_2103_02135.twoColorSplitEquiv_snd_fst_parts`,
    `Papers.arxiv_2103_02135.twoColorSplitEquiv_snd_snd_parts`,
    `Papers.arxiv_2103_02135.twoColorSplitEquiv_symm_apply_parts`: extensionality and the
    canonical splitting equivalence between `TwoColorEvenPartition n` and pairs
    $(\alpha, \lambda^{(3)}) \in \mathcal{P}_{1_{\{0\}}} \times \mathcal{P}_{2_{\{0\}}}$ summing
    to $n$.
- **The bijection $\Lambda_a : \mathcal{A}^n \simeq V_{2,4}^n$ and congruence mod $3$**:
  - `Papers.arxiv_2103_02135.V24ATail`: single-component staircase tail family
    `fun _ ↦ StaircasePartition`.
  - `Papers.arxiv_2103_02135.lambdaAEquiv`,
    `Papers.arxiv_2103_02135.lambdaAEquiv_tailWeights_zero`,
    `Papers.arxiv_2103_02135.lambdaAEquiv_tail_parts`,
    `Papers.arxiv_2103_02135.lambdaAEquiv_head_zero_parts`,
    `Papers.arxiv_2103_02135.lambdaAEquiv_head_one_parts`,
    `Papers.arxiv_2103_02135.lambdaAEquiv_head_two_parts`: bijection $\Lambda_a$ from
    `TwoColorEvenPartition n` to `VElement 2 1 V24ATail n` sending
    $\lambda \mapsto (\lambda^{(1)}, \lambda^{(2)}, \lambda^{(3)}, \lambda^{(4)})$ via
    `twoColorSplitEquiv` and `twoCoreQuotientEquiv`, together with coordinate API lemmas.
  - `Papers.arxiv_2103_02135.v24ATail_sum_mod_three_ne_two`,
    `Papers.arxiv_2103_02135.twoColorEven_orbits_mod_three`,
    `Papers.arxiv_2103_02135.twoColorEven_congruence_mod_three`,
    `Papers.arxiv_2103_02135.twoColorEven_congruence_mod_three_mod`,
    `Papers.arxiv_2103_02135.twoColorEven_equidistribution_mod_three`: tail-weight obstruction
    modulo `3`, $3$-element orbit decomposition, Ramanujan-type congruence $3 \mid a(3n + 2)$, and
    equidistribution of $r_V \pmod{3}$.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (`\mathcal{A}` on lines 137 and 144–145, `\eqref{a-3}` on line 159):
  `TwoColorEvenPartition`, `twoColorEven_congruence_mod_three`.
- Section 4 (Lemma `\ref{Lambda}`, lines 591–604):
  `twoColorSplitEquiv`, `V24ATail`, `lambdaAEquiv`.
- Section 4 (Proof of `\eqref{a-3}`, line 606):
  `v24ATail_sum_mod_three_ne_two`, `twoColorEven_orbits_mod_three`,
  `twoColorEven_congruence_mod_three`, `twoColorEven_congruence_mod_three_mod`,
  `twoColorEven_equidistribution_mod_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_02135

/-! ### Carrier $\mathcal{A}^n$ and color splitting -/

/-- Two-colored integer partitions of `n` using colors `0` ($r$) and `1` ($b$) such that every
part of color `1` is even. -/
abbrev TwoColorEvenPartition (n : ℕ) : Type :=
  { Λ : Combinatorics.ColoredPartition (fun _ ↦ 2) n // ∀ p ∈ Λ.parts, p.2 = 1 → Even p.1 }

/-- Extensionality for `TwoColorEvenPartition n` by equality of underlying part multisets. -/
theorem TwoColorEvenPartition.ext_parts {n : ℕ} {Λ₁ Λ₂ : TwoColorEvenPartition n}
    (h : Λ₁.1.parts = Λ₂.1.parts) : Λ₁ = Λ₂ :=
  Subtype.ext (Combinatorics.ColoredPartition.ext h)

private theorem filter_color_zero_add_one {n : ℕ}
    (Λ : Combinatorics.ColoredPartition (fun _ ↦ 2) n) :
    Λ.parts.filter (·.2 = 0) + Λ.parts.filter (·.2 = 1) = Λ.parts := by
  have hnot : Λ.parts.filter (·.2 ≠ 0) = Λ.parts.filter (·.2 = 1) := by
    refine Multiset.filter_congr fun p hp ↦ ?_
    have hlt : p.2 < 2 := Λ.parts_color hp
    omega
  rw [← hnot, Multiset.filter_add_not]

private theorem map_fst_pair_filter {s : Multiset (ℕ × ℕ)} (c : ℕ) :
    ((s.filter (·.2 = c)).map Prod.fst).map (·, c) = s.filter (·.2 = c) := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id' (s.filter (·.2 = c))]
  exact Multiset.map_congr rfl fun p hp ↦ Prod.ext rfl (Multiset.mem_filter.mp hp).2.symm

private theorem filter_map_pair_same (s : Multiset ℕ) (c : ℕ) :
    (s.map (·, c)).filter (fun x : ℕ × ℕ ↦ x.2 = c) = s.map (·, c) :=
  Multiset.filter_eq_self.mpr fun p hp ↦ by
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hp
    rfl

private theorem filter_map_pair_ne (s : Multiset ℕ) (c d : ℕ) (hcd : c ≠ d) :
    (s.map (·, c)).filter (fun x : ℕ × ℕ ↦ x.2 = d) = 0 :=
  Multiset.filter_eq_nil.mpr fun p hp ↦ by
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hp
    exact hcd

/-- Splitting bijection between `TwoColorEvenPartition n` and pairs consisting of an ordinary
partition $\alpha \vdash k$ (color `0`) and a partition $\lambda^{(3)} \vdash n - k$ into even
parts (color `1`). -/
def twoColorSplitEquiv (n : ℕ) :
    TwoColorEvenPartition n ≃
      Σ k : Fin (n + 1), Nat.Partition k.1 × MultipleParts 2 (n - k.1) where
  toFun Λ :=
    let rParts := (Λ.1.parts.filter (·.2 = 0)).map Prod.fst
    let bParts := (Λ.1.parts.filter (·.2 = 1)).map Prod.fst
    have hsum : rParts.sum + bParts.sum = n := by
      dsimp only [rParts, bParts]
      rw [← Multiset.sum_add, ← Multiset.map_add, filter_color_zero_add_one Λ.1, Λ.1.parts_sum]
    ⟨⟨rParts.sum, Nat.lt_succ_of_le (by omega)⟩,
      { parts := rParts
        parts_pos := fun ha ↦ by
          obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp ha
          exact Λ.1.parts_pos (Multiset.mem_of_mem_filter hp)
        parts_sum := rfl },
      ⟨{ parts := bParts
         parts_pos := fun ha ↦ by
           obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp ha
           exact Λ.1.parts_pos (Multiset.mem_of_mem_filter hp)
         parts_sum := by dsimp only; omega },
       fun a ha ↦ by
         obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp ha
         obtain ⟨hmem, hc⟩ := Multiset.mem_filter.mp hp
         exact even_iff_two_dvd.mp (Λ.2 p hmem hc)⟩⟩
  invFun x :=
    ⟨{ parts := x.2.1.parts.map (·, 0) + x.2.2.1.parts.map (·, 1)
       parts_pos := fun hp ↦ by
         rcases Multiset.mem_add.mp hp with hp | hp
         · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hp
           exact x.2.1.parts_pos ha
         · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hp
           exact x.2.2.1.parts_pos ha
       parts_color := fun hp ↦ by
         rcases Multiset.mem_add.mp hp with hp | hp <;>
           obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hp
         · exact (by decide : 0 < 2)
         · exact (by decide : 1 < 2)
       parts_sum := by
         have hk : x.1.1 ≤ n := Nat.lt_succ_iff.mp x.1.2
         simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_map, Function.comp_def,
           Multiset.map_id', x.2.1.parts_sum, x.2.2.1.parts_sum]
         omega },
     fun p hp hc ↦ by
       rcases Multiset.mem_add.mp hp with hp | hp
       · obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hp
         exact absurd hc (by simp)
       · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hp
         exact even_iff_two_dvd.mpr (x.2.2.dvd_of_mem_parts ha)⟩
  left_inv Λ := TwoColorEvenPartition.ext_parts (by
    dsimp only
    rw [map_fst_pair_filter, map_fst_pair_filter, filter_color_zero_add_one])
  right_inv x := by
    rcases x with ⟨k, p, q⟩
    have hf0 : ((p.parts.map (·, 0) + q.1.parts.map (·, 1)).filter
        (fun x : ℕ × ℕ ↦ x.2 = 0)).map Prod.fst = p.parts := by
      rw [Multiset.filter_add, filter_map_pair_same p.parts 0,
        filter_map_pair_ne q.1.parts 1 0 (by decide), add_zero, Multiset.map_map]
      simp
    have hf1 : ((p.parts.map (·, 0) + q.1.parts.map (·, 1)).filter
        (fun x : ℕ × ℕ ↦ x.2 = 1)).map Prod.fst = q.1.parts := by
      rw [Multiset.filter_add, filter_map_pair_ne p.parts 0 1 (by decide),
        filter_map_pair_same q.1.parts 1, zero_add, Multiset.map_map]
      simp
    have hk : (((p.parts.map (·, 0) + q.1.parts.map (·, 1)).filter
        (fun x : ℕ × ℕ ↦ x.2 = 0)).map Prod.fst).sum = k.1 := by
      rw [hf0, p.parts_sum]
    let F : Fin (n + 1) → Type := fun k ↦ Nat.Partition k.1 × MultipleParts 2 (n - k.1)
    have hext : ∀ {k₁ k₂ : Fin (n + 1)} (hk : k₁ = k₂)
        {a₁ : Nat.Partition k₁.1 × MultipleParts 2 (n - k₁.1)}
        {a₂ : Nat.Partition k₂.1 × MultipleParts 2 (n - k₂.1)},
        a₁.1.parts = a₂.1.parts → a₁.2.1.parts = a₂.2.1.parts →
        (@Sigma.mk _ F k₁ a₁ = @Sigma.mk _ F k₂ a₂) := by
      intro k₁ k₂ hk'
      subst hk'
      intro a₁ a₂ h1 h2
      exact congrArg (Sigma.mk k₁) (Prod.ext (Nat.Partition.ext h1) (MultipleParts.ext_parts h2))
    exact hext (Fin.ext hk) hf0 hf1

/-- Sum of color-`0` (`r`) parts selected by `twoColorSplitEquiv`. -/
@[simp, grind =]
theorem twoColorSplitEquiv_fst_val (n : ℕ) (Λ : TwoColorEvenPartition n) :
    (twoColorSplitEquiv n Λ).1.1 = ((Λ.1.parts.filter (·.2 = 0)).map Prod.fst).sum := by
  rfl

/-- Multiset of color-`0` (`r`) parts produced by `twoColorSplitEquiv`. -/
@[simp, grind =]
theorem twoColorSplitEquiv_snd_fst_parts (n : ℕ) (Λ : TwoColorEvenPartition n) :
    (twoColorSplitEquiv n Λ).2.1.parts = (Λ.1.parts.filter (·.2 = 0)).map Prod.fst := by
  rfl

/-- Multiset of color-`1` (`b`) parts produced by `twoColorSplitEquiv`. -/
@[simp, grind =]
theorem twoColorSplitEquiv_snd_snd_parts (n : ℕ) (Λ : TwoColorEvenPartition n) :
    (twoColorSplitEquiv n Λ).2.2.1.parts = (Λ.1.parts.filter (·.2 = 1)).map Prod.fst := by
  rfl

/-- Underlying colored parts of the inverse image under `twoColorSplitEquiv`. -/
@[simp, grind =]
theorem twoColorSplitEquiv_symm_apply_parts (n : ℕ)
    (x : Σ k : Fin (n + 1), Nat.Partition k.1 × MultipleParts 2 (n - k.1)) :
    ((twoColorSplitEquiv n).symm x).1.parts =
      x.2.1.parts.map (·, 0) + x.2.2.1.parts.map (·, 1) := by
  rfl

/-! ### The bijection $\Lambda_a : \mathcal{A}^n \simeq V_{2,4}^n$ and congruence mod $3$ -/

/-- Tail family for $V_{2,4}$: a single staircase partition component. -/
abbrev V24ATail : Fin 1 → ℕ → Type :=
  fun _ ↦ StaircasePartition

private theorem twoCoreQuotient_symm_heq {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (c₁ : Fin (m₁ + 1)) (p₄₁ : StaircasePartition c₁.1) (k₁' : Fin (m₁ - c₁.1 + 1))
    (p₁₁ : MultipleParts 2 k₁'.1) (p₂₁ : MultipleParts 2 (m₁ - c₁.1 - k₁'.1))
    (r₂ : Σ c : Fin (m₂ + 1), StaircasePartition c.1 ×
      Σ k' : Fin (m₂ - c.1 + 1), MultipleParts 2 k'.1 × MultipleParts 2 (m₂ - c.1 - k'.1))
    (hc : c₁.1 = r₂.1.1) (hp₄ : HEq p₄₁ r₂.2.1) (hk' : k₁'.1 = r₂.2.2.1.1)
    (hp₁ : HEq p₁₁ r₂.2.2.2.1) (hp₂ : HEq p₂₁ r₂.2.2.2.2) :
    HEq ((twoCoreQuotientEquiv m₁).symm ⟨c₁, p₄₁, k₁', p₁₁, p₂₁⟩)
      ((twoCoreQuotientEquiv m₂).symm r₂) := by
  subst hm
  rcases r₂ with ⟨c₂, p₄₂, k₂', p₁₂, p₂₂⟩
  dsimp only at hc hp₄ hk' hp₁ hp₂
  obtain rfl : c₁ = c₂ := Fin.ext hc
  obtain rfl : p₄₁ = p₄₂ := eq_of_heq hp₄
  obtain rfl : k₁' = k₂' := Fin.ext hk'
  obtain rfl : p₁₁ = p₁₂ := eq_of_heq hp₁
  obtain rfl : p₂₁ = p₂₂ := eq_of_heq hp₂
  rfl

private theorem splitSigma_eq {n : ℕ} {k₁ k₂ : Fin (n + 1)} (heq : k₁ = k₂)
    {x₁ : Nat.Partition k₁.1 × MultipleParts 2 (n - k₁.1)}
    {x₂ : Nat.Partition k₂.1 × MultipleParts 2 (n - k₂.1)}
    (h1 : HEq x₁.1 x₂.1) (h2 : x₁.2.1.parts = x₂.2.1.parts) :
    @Sigma.mk _ (fun k : Fin (n + 1) ↦ Nat.Partition k.1 × MultipleParts 2 (n - k.1)) k₁ x₁ =
      Sigma.mk k₂ x₂ := by
  subst heq
  exact congrArg (Sigma.mk k₁) (Prod.ext (eq_of_heq h1) (MultipleParts.ext_parts h2))

private theorem tailFun_heq {a : ℕ} (p : StaircasePartition a)
    (tw : Fin 1 → ℕ) (f : ∀ i : Fin 1, V24ATail i (tw i))
    (htw : (fun _ : Fin 1 ↦ a) = tw) (hp : HEq p (f 0)) :
    HEq (fun _ : Fin 1 ↦ p) f := by
  subst htw
  exact heq_of_eq (funext fun i ↦ by
    obtain rfl : i = 0 := Fin.eq_zero i
    exact eq_of_heq hp)

/-- The bijection $\Lambda_a : \mathcal{A}^n \simeq V_{2,4}^n$ composing `twoColorSplitEquiv` with
`twoCoreQuotientEquiv` on the color-`r` partition $\alpha$ and placing the color-`b` partition
$\lambda^{(3)}$ in the third head coordinate. -/
noncomputable def lambdaAEquiv (n : ℕ) :
    TwoColorEvenPartition n ≃ VElement 2 1 V24ATail n :=
  let castMP : ∀ {a b : ℕ}, a = b → MultipleParts 2 a → MultipleParts 2 b :=
    fun h p ↦ ⟨⟨p.1.parts, p.1.parts_pos, p.1.parts_sum.trans h⟩, p.2⟩
  let splitToV : (Σ k : Fin (n + 1), Nat.Partition k.1 × MultipleParts 2 (n - k.1)) ≃
      VElement 2 1 V24ATail n :=
    { toFun := fun ⟨k, α, p₃⟩ ↦
        let res := twoCoreQuotientEquiv k.1 α
        let c := res.1
        let p₄ := res.2.1
        let k' := res.2.2.1
        let p₁ := res.2.2.2.1
        let p₂ := res.2.2.2.2
        { headWeights
            | 0 => k'.1
            | 1 => k.1 - c.1 - k'.1
            | 2 => n - k.1
          tailWeights := fun _ ↦ c.1
          sum_weights := by
            have hk : k.1 ≤ n := Nat.lt_succ_iff.mp k.2
            have hc : c.1 ≤ k.1 := Nat.lt_succ_iff.mp c.2
            have hk' : k'.1 ≤ k.1 - c.1 := Nat.lt_succ_iff.mp k'.2
            rw [Fin.sum_univ_three, Fin.sum_univ_one]
            dsimp only
            omega
          head
            | 0 => p₁
            | 1 => p₂
            | 2 => p₃
          tail := fun _ ↦ p₄ }
      invFun v :=
        have hsum : v.headWeights 0 + v.headWeights 1 + v.headWeights 2 + v.tailWeights 0 = n := by
          have hw := v.sum_weights
          rw [Fin.sum_univ_three, Fin.sum_univ_one] at hw
          exact hw
        let kVal := v.tailWeights 0 + v.headWeights 0 + v.headWeights 1
        let c : Fin (kVal + 1) := ⟨v.tailWeights 0, by dsimp only [kVal]; omega⟩
        let k' : Fin (kVal - c.1 + 1) := ⟨v.headWeights 0, by dsimp only [c, kVal]; omega⟩
        let α := (twoCoreQuotientEquiv kVal).symm
          ⟨c, v.tail 0, k', v.head 0,
            castMP (by dsimp only [c, k', kVal]; omega) (v.head 1)⟩
        ⟨⟨kVal, by dsimp only [kVal]; omega⟩,
          (α, castMP (by dsimp only [kVal]; omega) (v.head 2))⟩
      left_inv := fun ⟨k, α, p₃⟩ ↦ by
        dsimp only
        let res := twoCoreQuotientEquiv k.1 α
        have hk : k.1 ≤ n := Nat.lt_succ_iff.mp k.2
        have hc : res.1.1 ≤ k.1 := Nat.lt_succ_iff.mp res.1.2
        have hk' : res.2.2.1.1 ≤ k.1 - res.1.1 := Nat.lt_succ_iff.mp res.2.2.1.2
        have hkVal : res.1.1 + res.2.2.1.1 + (k.1 - res.1.1 - res.2.2.1.1) = k.1 := by omega
        have hcast : ∀ {a b : ℕ} (h : a = b) (p : MultipleParts 2 a), HEq (castMP h p) p := by
          intro a b h p; subst h; rfl
        refine splitSigma_eq (Fin.ext hkVal) ?_ rfl
        dsimp only
        let c₁ : Fin (res.1.1 + res.2.2.1.1 + (k.1 - res.1.1 - res.2.2.1.1) + 1) :=
          ⟨res.1.1, by omega⟩
        let k₁' : Fin (res.1.1 + res.2.2.1.1 + (k.1 - res.1.1 - res.2.2.1.1) - c₁.1 + 1) :=
          ⟨res.2.2.1.1, by dsimp only [c₁]; omega⟩
        have hstep := twoCoreQuotient_symm_heq hkVal
          c₁ res.2.1 k₁' res.2.2.2.1 (castMP (by dsimp only [c₁, k₁']; omega) res.2.2.2.2) res
          rfl HEq.rfl rfl HEq.rfl (hcast (by dsimp only [c₁, k₁']; omega) res.2.2.2.2)
        exact hstep.trans (heq_of_eq ((twoCoreQuotientEquiv k.1).symm_apply_apply α))
      right_inv := fun v ↦ by
        have hsum : v.headWeights 0 + v.headWeights 1 + v.headWeights 2 + v.tailWeights 0 = n := by
          have hw := v.sum_weights
          rw [Fin.sum_univ_three, Fin.sum_univ_one] at hw
          exact hw
        let kVal := v.tailWeights 0 + v.headWeights 0 + v.headWeights 1
        let c : Fin (kVal + 1) := ⟨v.tailWeights 0, by dsimp only [kVal]; omega⟩
        let k' : Fin (kVal - c.1 + 1) := ⟨v.headWeights 0, by dsimp only [c, kVal]; omega⟩
        let tup := (⟨c, v.tail 0, k', v.head 0,
            castMP (by dsimp only [c, k', kVal]; omega) (v.head 1)⟩ :
          Σ c : Fin (kVal + 1), StaircasePartition c.1 ×
            Σ k' : Fin (kVal - c.1 + 1),
              { p : Nat.Partition k'.1 // ∀ a ∈ p.parts, 2 ∣ a } ×
              { p : Nat.Partition (kVal - c.1 - k'.1) // ∀ a ∈ p.parts, 2 ∣ a })
        have happ : twoCoreQuotientEquiv kVal ((twoCoreQuotientEquiv kVal).symm tup) = tup :=
          (twoCoreQuotientEquiv kVal).apply_symm_apply tup
        refine VElement.eq_of_head_parts_eq (fun i ↦ ?_) ?_ ?_
        · rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with h | h | h
          · obtain rfl : i = 0 := Fin.ext h
            change ((twoCoreQuotientEquiv kVal
              ((twoCoreQuotientEquiv kVal).symm tup)).2.2.2.1.1.parts) = (v.head 0).1.parts
            rw [happ]
          · obtain rfl : i = 1 := Fin.ext h
            change ((twoCoreQuotientEquiv kVal
              ((twoCoreQuotientEquiv kVal).symm tup)).2.2.2.2.1.parts) = (v.head 1).1.parts
            rw [happ]
          · obtain rfl : i = 2 := Fin.ext h
            rfl
        · funext i
          obtain rfl : i = 0 := Fin.eq_zero i
          change (twoCoreQuotientEquiv kVal ((twoCoreQuotientEquiv kVal).symm tup)).1.1 =
            v.tailWeights 0
          rw [happ]
        · have hgen : ∀ r, r = tup → HEq (fun _ : Fin 1 ↦ r.2.1) v.tail := fun r hr ↦ by
            subst hr
            exact tailFun_heq tup.2.1 v.tailWeights v.tail
              (funext fun i ↦ by obtain rfl : i = 0 := Fin.eq_zero i; rfl) HEq.rfl
          exact hgen _ happ }
  (twoColorSplitEquiv n).trans splitToV

/-- Tail weight of `lambdaAEquiv n Λ` equals the 2-core weight of the color-`r` component. -/
@[simp, grind =]
theorem lambdaAEquiv_tailWeights_zero (n : ℕ) (Λ : TwoColorEvenPartition n) :
    (lambdaAEquiv n Λ).tailWeights 0 =
      (twoCoreQuotientEquiv (twoColorSplitEquiv n Λ).1.1 (twoColorSplitEquiv n Λ).2.1).1.1 := by
  rfl

/-- Parts of the staircase tail of `lambdaAEquiv n Λ`. -/
@[simp, grind =]
theorem lambdaAEquiv_tail_parts (n : ℕ) (Λ : TwoColorEvenPartition n) :
    ((lambdaAEquiv n Λ).tail 0).1.parts =
      (twoCoreQuotientEquiv (twoColorSplitEquiv n Λ).1.1
        (twoColorSplitEquiv n Λ).2.1).2.1.1.parts := by
  rfl

/-- Parts of the first head component of `lambdaAEquiv n Λ`. -/
@[simp, grind =]
theorem lambdaAEquiv_head_zero_parts (n : ℕ) (Λ : TwoColorEvenPartition n) :
    ((lambdaAEquiv n Λ).head 0).1.parts =
      (twoCoreQuotientEquiv (twoColorSplitEquiv n Λ).1.1
        (twoColorSplitEquiv n Λ).2.1).2.2.2.1.1.parts := by
  rfl

/-- Parts of the second head component of `lambdaAEquiv n Λ`. -/
@[simp, grind =]
theorem lambdaAEquiv_head_one_parts (n : ℕ) (Λ : TwoColorEvenPartition n) :
    ((lambdaAEquiv n Λ).head 1).1.parts =
      (twoCoreQuotientEquiv (twoColorSplitEquiv n Λ).1.1
        (twoColorSplitEquiv n Λ).2.1).2.2.2.2.1.parts := by
  rfl

/-- Parts of the third head component of `lambdaAEquiv n Λ`. -/
@[simp, grind =]
theorem lambdaAEquiv_head_two_parts (n : ℕ) (Λ : TwoColorEvenPartition n) :
    ((lambdaAEquiv n Λ).head 2).1.parts = (twoColorSplitEquiv n Λ).2.2.1.parts := by
  rfl

/-- Every element of $V_{2,4}^N$ with staircase tail `V24ATail` has tail weight sum not congruent
to `2` modulo `3`. -/
theorem v24ATail_sum_mod_three_ne_two (N : ℕ) (v : VElement 2 1 V24ATail N) :
    (∑ i : Fin 1, v.tailWeights i) % 3 ≠ 2 % 3 := by
  rw [Fin.sum_univ_one]
  exact mod_three_ne_two_of_staircasePartition (v.tail 0)

/-- The set `TwoColorEvenPartition (3 * n + 2)` decomposes into a finite partition of
`Fintype.card (TwoColorEvenPartition (3 * n + 2)) / 3` orbits of size `3` under an order-`3`
bijection `T`, such that `vrRank (lambdaAEquiv (3 * n + 2))` takes all `3` distinct values modulo
`3` on every orbit. -/
theorem twoColorEven_orbits_mod_three (n : ℕ) :
    ∃ P : Finpartition (Finset.univ : Finset (TwoColorEvenPartition (3 * n + 2))),
      ∃ T : TwoColorEvenPartition (3 * n + 2) ≃ TwoColorEvenPartition (3 * n + 2),
        (∀ x, T (T (T x)) = x) ∧
        P.parts.card = Fintype.card (TwoColorEvenPartition (3 * n + 2)) / 3 ∧
        ∀ O ∈ P.parts, O.card = 3 ∧
          (O.image (fun x ↦ (vrRank (lambdaAEquiv (3 * n + 2)) x : ZMod 3))).card = 3 ∧
          ∀ x ∈ O, O = {x, T x, T (T x)} :=
  hlw_zz_orbits (lambdaAEquiv (3 * n + 2)) v24ATail_sum_mod_three_ne_two

/-- Ramanujan-type congruence $a(3n + 2) \equiv 0 \pmod{3}$: `3` divides the cardinality of
`TwoColorEvenPartition (3 * n + 2)`. -/
theorem twoColorEven_congruence_mod_three (n : ℕ) :
    3 ∣ Fintype.card (TwoColorEvenPartition (3 * n + 2)) :=
  hlw_zz_congruence (lambdaAEquiv (3 * n + 2)) v24ATail_sum_mod_three_ne_two

/-- Residue form of `twoColorEven_congruence_mod_three`. -/
theorem twoColorEven_congruence_mod_three_mod (n : ℕ) :
    Fintype.card (TwoColorEvenPartition (3 * n + 2)) % 3 = 0 :=
  hlw_zz_congruence_mod (lambdaAEquiv (3 * n + 2)) v24ATail_sum_mod_three_ne_two

/-- Equidistribution of the $V_R$-rank modulo `3` on `TwoColorEvenPartition (3 * n + 2)`: every
residue class modulo `3` contains one third of all elements. -/
theorem twoColorEven_equidistribution_mod_three (n : ℕ) (c : ZMod 3) :
    Fintype.card { x : TwoColorEvenPartition (3 * n + 2) //
      (vrRank (lambdaAEquiv (3 * n + 2)) x : ZMod 3) = c } =
      Fintype.card (TwoColorEvenPartition (3 * n + 2)) / 3 :=
  hlw_zz_equidistribution (lambdaAEquiv (3 * n + 2)) v24ATail_sum_mod_three_ne_two c

end Papers.arxiv_2103_02135
