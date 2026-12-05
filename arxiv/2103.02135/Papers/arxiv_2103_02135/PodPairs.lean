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

public import Papers.arxiv_2103_02135.OddStaircaseOverline
public import Papers.arxiv_2103_02135.VRRank
public import Papers.arxiv_2103_02135.WrightBijection

import Papers.arxiv_2103_02135.TwoCoreQuotient

/-!
# Bipartitions with Odd Parts Distinct Mod 3 (`arXiv:2103.02135`)

Lean 4 (`v4.36.0-rc2`, `module` system) formalization under standard Lean axioms of
$\mathcal{POD}_{-2}^n$, the bijection $\Lambda_{pod} : \mathcal{POD}_{-2}^n \to V_{2,4}^n$, and
$pod_{-2}(3n + 2) \equiv 0 \pmod{3}$ from Section 5 (Lemma `\ref{Omega}` and `\eqref{pod-3}`)
of Robert X. J. Hao, *Combinatorial proofs of the Ramanujan type congruences modulo 3*, Discrete
Mathematics (2022), `arXiv:2103.02135` (`main.tex`).

## Main declarations

- `PodPair`, `V24PodTail`: $\mathcal{POD}_{-2}^n$ and its `OddStaircaseOverline` tail family.
- `castMultipleParts`, `castOddDistincts`, `partitionHalfEquivMultipleParts`,
  `evensEquivMultipleParts`, `podReindexEquiv`, `podPreEquiv`, `podMidToV`, `lambdaPodEquiv`:
  the bijection $\Lambda_{pod} : \mathcal{POD}_{-2}^n \to V_{2,4}^n$ with head and tail API.
- `v24PodTail_sum_mod_three_ne_two`, `pod_pair_orbits_mod_three`,
  `pod_pair_congruence_mod_three`, `pod_pair_congruence_mod_three_mod`,
  `pod_pair_equidistribution_mod_three`: $3$-element orbits, mod-`3` congruence, and $V_R$-rank
  equidistribution.

## Source correspondence

Corresponds to `main.tex`, Section 1 & Section 5:
- `\mathcal{POD}_{-2}` and Lemma `\ref{Omega}` (lines 136, 151–152, 638–729): `PodPair`,
  `V24PodTail`, `podPreEquiv`, `podMidToV`, `lambdaPodEquiv`.
- Congruence `\eqref{pod-3}` (lines 160, 730–732): `v24PodTail_sum_mod_three_ne_two`,
  `pod_pair_orbits_mod_three`, `pod_pair_congruence_mod_three`,
  `pod_pair_equidistribution_mod_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_02135

/-! ### Bipartitions with Odd Parts Distinct ($\mathcal{POD}_{-2}^n$) and $\Lambda_{pod}$ -/

/-- Bipartitions of `n` whose odd parts in both components are distinct. -/
abbrev PodPair (n : ℕ) : Type :=
  Σ k : Fin (n + 1),
    { p // p ∈ Nat.Partition.oddDistinctParts k.1 } ×
      { q // q ∈ Nat.Partition.oddDistinctParts (n - k.1) }

/-- Tail family for $V_{2,4}$: a single component in `OddStaircaseOverline`. -/
abbrev V24PodTail : Fin 1 → ℕ → Type :=
  fun _ ↦ OddStaircaseOverline

private theorem even_of_multipleParts_two {w : ℕ} (p : MultipleParts 2 w) : Even w :=
  even_iff_two_dvd.mpr (p.1.parts_sum ▸ Multiset.dvd_sum p.2)

/-- Weight-cast helper on `MultipleParts t`. -/
def castMultipleParts {t a b : ℕ} (h : a = b) (p : MultipleParts t a) : MultipleParts t b :=
  ⟨⟨p.1.parts, p.1.parts_pos, p.1.parts_sum.trans h⟩, p.2⟩

/-- Weight-cast helper on `{ p // p ∈ Nat.Partition.oddDistincts a }`. -/
def castOddDistincts {a b : ℕ} (h : a = b)
    (d : { p // p ∈ Nat.Partition.oddDistincts a }) :
    { p // p ∈ Nat.Partition.oddDistincts b } := by
  subst h; exact d

/-- Equivalence between ordinary partitions of `w / 2` and partitions of `w` into even parts
(`MultipleParts 2 w`), when `Even w`. -/
def partitionHalfEquivMultipleParts (w : ℕ) (hw : Even w) :
    Nat.Partition (w / 2) ≃ MultipleParts 2 w :=
  (twoScaleEquiv (w / 2)).trans
    { toFun := castMultipleParts (Nat.mul_div_cancel' (even_iff_two_dvd.mp hw))
      invFun := castMultipleParts (Nat.mul_div_cancel' (even_iff_two_dvd.mp hw)).symm
      left_inv := fun _ ↦ MultipleParts.ext_parts rfl
      right_inv := fun _ ↦ MultipleParts.ext_parts rfl }

/-- Underlying part multiset after mapping a half-partition via
`partitionHalfEquivMultipleParts`. -/
@[simp, grind =]
theorem partitionHalfEquivMultipleParts_parts (w : ℕ) (hw : Even w)
    (p : Nat.Partition (w / 2)) :
    (partitionHalfEquivMultipleParts w hw p).1.parts = p.parts.map (2 * ·) :=
  twoScaleEquiv_apply_parts (w / 2) p

/-- Equivalence between `{ π : Nat.Partition w // π ∈ evens w }` and `MultipleParts 2 w`. -/
def evensEquivMultipleParts (w : ℕ) :
    { π : Nat.Partition w // π ∈ evens w } ≃ MultipleParts 2 w where
  toFun π := ⟨π.1, fun a ha ↦ even_iff_two_dvd.mp (mem_evens.mp π.2 a ha)⟩
  invFun p := ⟨p.1, mem_evens.mpr fun a ha ↦ even_iff_two_dvd.mpr (p.2 a ha)⟩
  left_inv _ := Subtype.ext (Nat.Partition.ext rfl)
  right_inv _ := MultipleParts.ext_parts rfl

/-- Underlying part multiset of `evensEquivMultipleParts w π`. -/
@[simp, grind =]
theorem evensEquivMultipleParts_parts (w : ℕ)
    (π : { π : Nat.Partition w // π ∈ evens w }) :
    (evensEquivMultipleParts w π).1.parts = π.1.parts := by
  rfl

private abbrev PodOddPair (r : ℕ) :=
  Σ o : Fin (r + 1),
    { d₁ // d₁ ∈ Nat.Partition.oddDistincts o.1 } ×
      { d₂ // d₂ ∈ Nat.Partition.oddDistincts (r - o.1) }

private abbrev ModWrightRhs (r : ℕ) :=
  Σ e : Fin (r + 1), { π // π ∈ evens e.1 } × { m : ℤ // m.natAbs ^ 2 = r - e.1 }

private abbrev PodPreTarget (n : ℕ) :=
  Σ e₁ : Fin (n + 1), MultipleParts 2 e₁.1 ×
    Σ e₂ : Fin (n - e₁.1 + 1), MultipleParts 2 e₂.1 × PodOddPair (n - e₁.1 - e₂.1)

private abbrev PodLhs (n : ℕ) :=
  Σ k : Fin (n + 1),
    (Σ o : { o : Fin (k.1 + 1) // Even (k.1 - o.1) },
      { d // d ∈ Nat.Partition.oddDistincts o.1.1 } × MultipleParts 2 (k.1 - o.1.1)) ×
    (Σ o : { o : Fin (n - k.1 + 1) // Even (n - k.1 - o.1) },
      { d // d ∈ Nat.Partition.oddDistincts o.1.1 } × MultipleParts 2 (n - k.1 - o.1.1))

private theorem castOddDistincts_parts {a b : ℕ} (h : a = b)
    (d : { p // p ∈ Nat.Partition.oddDistincts a }) :
    (castOddDistincts h d).1.parts = d.1.parts := by
  subst h; rfl

private theorem podReindex_lhs_ext {n : ℕ} {k₁ k₂ : Fin (n + 1)} (hk : k₁.1 = k₂.1)
    {o₁₁ : { o : Fin (k₁.1 + 1) // Even (k₁.1 - o.1) }}
    {o₁₂ : { o : Fin (k₂.1 + 1) // Even (k₂.1 - o.1) }} (ho₁ : o₁₁.1.1 = o₁₂.1.1)
    {d₁₁ : { p // p ∈ Nat.Partition.oddDistincts o₁₁.1.1 }}
    {d₁₂ : { p // p ∈ Nat.Partition.oddDistincts o₁₂.1.1 }} (hd₁ : d₁₁.1.parts = d₁₂.1.parts)
    {p₁₁ : MultipleParts 2 (k₁.1 - o₁₁.1.1)} {p₁₂ : MultipleParts 2 (k₂.1 - o₁₂.1.1)}
    (hp₁ : p₁₁.1.parts = p₁₂.1.parts)
    {o₂₁ : { o : Fin (n - k₁.1 + 1) // Even (n - k₁.1 - o.1) }}
    {o₂₂ : { o : Fin (n - k₂.1 + 1) // Even (n - k₂.1 - o.1) }} (ho₂ : o₂₁.1.1 = o₂₂.1.1)
    {d₂₁ : { p // p ∈ Nat.Partition.oddDistincts o₂₁.1.1 }}
    {d₂₂ : { p // p ∈ Nat.Partition.oddDistincts o₂₂.1.1 }} (hd₂ : d₂₁.1.parts = d₂₂.1.parts)
    {p₂₁ : MultipleParts 2 (n - k₁.1 - o₂₁.1.1)} {p₂₂ : MultipleParts 2 (n - k₂.1 - o₂₂.1.1)}
    (hp₂ : p₂₁.1.parts = p₂₂.1.parts) :
    (⟨k₁, (⟨o₁₁, (d₁₁, p₁₁)⟩, ⟨o₂₁, (d₂₁, p₂₁)⟩)⟩ : PodLhs n) =
      ⟨k₂, (⟨o₁₂, (d₁₂, p₁₂)⟩, ⟨o₂₂, (d₂₂, p₂₂)⟩)⟩ := by
  obtain rfl : k₁ = k₂ := Fin.ext hk
  obtain rfl : o₁₁ = o₁₂ := Subtype.ext (Fin.ext ho₁)
  obtain rfl : o₂₁ = o₂₂ := Subtype.ext (Fin.ext ho₂)
  congr 1
  exact Prod.ext
    (congrArg (Sigma.mk o₁₁)
      (Prod.ext (Subtype.ext (Nat.Partition.ext hd₁)) (MultipleParts.ext_parts hp₁)))
    (congrArg (Sigma.mk o₂₁)
      (Prod.ext (Subtype.ext (Nat.Partition.ext hd₂)) (MultipleParts.ext_parts hp₂)))

private theorem podReindex_rhs_ext {n : ℕ} {e₁₁ e₁₂ : Fin (n + 1)} (he₁ : e₁₁.1 = e₁₂.1)
    {p₁₁ : MultipleParts 2 e₁₁.1} {p₁₂ : MultipleParts 2 e₁₂.1}
    (hp₁ : p₁₁.1.parts = p₁₂.1.parts)
    {e₂₁ : Fin (n - e₁₁.1 + 1)} {e₂₂ : Fin (n - e₁₂.1 + 1)} (he₂ : e₂₁.1 = e₂₂.1)
    {p₂₁ : MultipleParts 2 e₂₁.1} {p₂₂ : MultipleParts 2 e₂₂.1}
    (hp₂ : p₂₁.1.parts = p₂₂.1.parts)
    {o₁ : Fin (n - e₁₁.1 - e₂₁.1 + 1)} {o₂ : Fin (n - e₁₂.1 - e₂₂.1 + 1)} (ho : o₁.1 = o₂.1)
    {d₁₁ : { p // p ∈ Nat.Partition.oddDistincts o₁.1 }}
    {d₁₂ : { p // p ∈ Nat.Partition.oddDistincts o₂.1 }} (hd₁ : d₁₁.1.parts = d₁₂.1.parts)
    {d₂₁ : { p // p ∈ Nat.Partition.oddDistincts (n - e₁₁.1 - e₂₁.1 - o₁.1) }}
    {d₂₂ : { p // p ∈ Nat.Partition.oddDistincts (n - e₁₂.1 - e₂₂.1 - o₂.1) }}
    (hd₂ : d₂₁.1.parts = d₂₂.1.parts) :
    (⟨e₁₁, (p₁₁, ⟨e₂₁, (p₂₁, ⟨o₁, (d₁₁, d₂₁)⟩)⟩)⟩ : PodPreTarget n) =
      ⟨e₁₂, (p₁₂, ⟨e₂₂, (p₂₂, ⟨o₂, (d₁₂, d₂₂)⟩)⟩)⟩ := by
  obtain rfl : e₁₁ = e₁₂ := Fin.ext he₁
  obtain rfl : e₂₁ = e₂₂ := Fin.ext he₂
  obtain rfl : o₁ = o₂ := Fin.ext ho
  congr 1
  exact Prod.ext (MultipleParts.ext_parts hp₁) (congrArg (Sigma.mk e₂₁)
    (Prod.ext (MultipleParts.ext_parts hp₂) (congrArg (Sigma.mk o₁)
      (Prod.ext (Subtype.ext (Nat.Partition.ext hd₁))
        (Subtype.ext (Nat.Partition.ext hd₂))))))

/-- Reindexing equivalence separating the even-part components `(e₁, e₂)` from the
odd-distinct bipartition `(d₁, d₂)` in `PodPair n`. -/
def podReindexEquiv (n : ℕ) :
    (Σ k : Fin (n + 1),
      (Σ o : { o : Fin (k.1 + 1) // Even (k.1 - o.1) },
        { d // d ∈ Nat.Partition.oddDistincts o.1.1 } × MultipleParts 2 (k.1 - o.1.1)) ×
      (Σ o : { o : Fin (n - k.1 + 1) // Even (n - k.1 - o.1) },
        { d // d ∈ Nat.Partition.oddDistincts o.1.1 } ×
          MultipleParts 2 (n - k.1 - o.1.1))) ≃
    (Σ e₁ : Fin (n + 1), MultipleParts 2 e₁.1 ×
      Σ e₂ : Fin (n - e₁.1 + 1), MultipleParts 2 e₂.1 ×
        (Σ o : Fin (n - e₁.1 - e₂.1 + 1),
          { d₁ // d₁ ∈ Nat.Partition.oddDistincts o.1 } ×
            { d₂ // d₂ ∈ Nat.Partition.oddDistincts (n - e₁.1 - e₂.1 - o.1) })) where
  toFun s :=
    let k := s.1.1; let o₁ := s.2.1.1.1.1; let o₂ := s.2.2.1.1.1
    let hk := Nat.lt_succ_iff.mp s.1.2
    let ho₁ := Nat.lt_succ_iff.mp s.2.1.1.1.2; let ho₂ := Nat.lt_succ_iff.mp s.2.2.1.1.2
    let e₁ : Fin (n + 1) := ⟨k - o₁, by omega⟩
    let e₂ : Fin (n - e₁.1 + 1) := ⟨n - k - o₂, by dsimp [e₁]; omega⟩
    let o₁' : Fin (n - e₁.1 - e₂.1 + 1) := ⟨o₁, by dsimp [e₁, e₂]; omega⟩
    ⟨e₁, (s.2.1.2.2, ⟨e₂, (s.2.2.2.2, ⟨o₁',
      (s.2.1.2.1, castOddDistincts (by dsimp only [e₁, e₂, o₁']; omega) s.2.2.2.1)⟩)⟩)⟩
  invFun t :=
    let e₁ := t.1.1; let e₂ := t.2.2.1.1; let o₁ := t.2.2.2.2.1.1
    let he₁ := Nat.lt_succ_iff.mp t.1.2
    let he₂ := Nat.lt_succ_iff.mp t.2.2.1.2; let ho₁ := Nat.lt_succ_iff.mp t.2.2.2.2.1.2
    let k : Fin (n + 1) := ⟨e₁ + o₁, by omega⟩
    let o₁' : Fin (k.1 + 1) := ⟨o₁, by dsimp [k]; omega⟩
    let o₂' : Fin (n - k.1 + 1) := ⟨n - e₁ - e₂ - o₁, by dsimp [k]; omega⟩
    ⟨k,
      (⟨⟨o₁', by dsimp only [k, o₁']; rw [show e₁ + o₁ - o₁ = e₁ by omega]
                 exact even_of_multipleParts_two t.2.1⟩,
        (t.2.2.2.2.2.1, castMultipleParts (by dsimp only [k, o₁']; omega) t.2.1)⟩,
       ⟨⟨o₂', by dsimp only [k, o₂']; rw [show n - (e₁ + o₁) - (n - e₁ - e₂ - o₁) = e₂ by omega]
                 exact even_of_multipleParts_two t.2.2.2.1⟩,
        (t.2.2.2.2.2.2, castMultipleParts (by dsimp only [k, o₂']; omega) t.2.2.2.1)⟩)⟩
  left_inv s := by
    rcases s with ⟨k, ⟨⟨o₁, he₁⟩, d₁, p₁⟩, ⟨⟨o₂, he₂⟩, d₂, p₂⟩⟩
    have hk := Nat.lt_succ_iff.mp k.2
    have ho₁ := Nat.lt_succ_iff.mp o₁.2; have ho₂ := Nat.lt_succ_iff.mp o₂.2
    refine podReindex_lhs_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      first | rfl | exact castOddDistincts_parts _ d₂ | (dsimp only; omega)
  right_inv t := by
    rcases t with ⟨e₁, p₁, e₂, p₂, o₁, d₁, d₂⟩
    have he₁ := Nat.lt_succ_iff.mp e₁.2; have he₂ := Nat.lt_succ_iff.mp e₂.2
    have ho₁ := Nat.lt_succ_iff.mp o₁.2
    refine podReindex_rhs_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      first | rfl | exact castOddDistincts_parts _ d₂ | (dsimp only; omega)

private def castOddStaircaseOverline {a b : ℕ} (h : a = b) (x : OddStaircaseOverline a) :
    OddStaircaseOverline b := by
  subst h; exact x

private theorem castOddStaircaseOverline_eq {a b : ℕ} (h : a = b) (x : OddStaircaseOverline a) :
    (castOddStaircaseOverline h x).1.1.parts = x.1.1.parts ∧
      (castOddStaircaseOverline h x).1.2 = x.1.2 ∧
      HEq (castOddStaircaseOverline h x) x := by
  subst h; exact ⟨rfl, rfl, HEq.rfl⟩

private theorem modWrightRhs_sigma_eq {r : ℕ}
    {e₁ e₂ : Fin (r + 1)} (he : e₁.1 = e₂.1)
    {p₁ : { π : Nat.Partition e₁.1 // π ∈ evens e₁.1 }}
    {p₂ : { π : Nat.Partition e₂.1 // π ∈ evens e₂.1 }} (hp : p₁.1.parts = p₂.1.parts)
    {m₁ : { m : ℤ // m.natAbs ^ 2 = r - e₁.1 }}
    {m₂ : { m : ℤ // m.natAbs ^ 2 = r - e₂.1 }} (hm : m₁.1 = m₂.1) :
    (⟨e₁, (p₁, m₁)⟩ : ModWrightRhs r) = ⟨e₂, (p₂, m₂)⟩ := by
  obtain rfl : e₁ = e₂ := Fin.ext he
  exact congrArg (Sigma.mk e₁) (Prod.ext (Subtype.ext (Nat.Partition.ext hp)) (Subtype.ext hm))

/-- Splitting equivalence separating `PodPair n` into the two even-part components
`(λ⁽¹⁾, λ⁽²⁾)` and the remaining bipartition into distinct odd parts. -/
def podPreEquiv (n : ℕ) :
    PodPair n ≃
      (Σ e₁ : Fin (n + 1), MultipleParts 2 e₁.1 ×
        Σ e₂ : Fin (n - e₁.1 + 1), MultipleParts 2 e₂.1 ×
          (Σ o : Fin (n - e₁.1 - e₂.1 + 1),
            { d₁ // d₁ ∈ Nat.Partition.oddDistincts o.1 } ×
              { d₂ // d₂ ∈ Nat.Partition.oddDistincts (n - e₁.1 - e₂.1 - o.1) })) :=
  (Equiv.sigmaCongrRight fun k : Fin (n + 1) ↦
    Equiv.prodCongr
      ((Nat.Partition.oddDistinctPartsEquiv k.1).trans
        (Equiv.sigmaCongrRight fun o ↦
          Equiv.prodCongr (Equiv.refl _) (partitionHalfEquivMultipleParts (k.1 - o.1.1) o.2)))
      ((Nat.Partition.oddDistinctPartsEquiv (n - k.1)).trans
        (Equiv.sigmaCongrRight fun o ↦
          Equiv.prodCongr (Equiv.refl _)
            (partitionHalfEquivMultipleParts (n - k.1 - o.1.1) o.2)))).trans
    (podReindexEquiv n)

private theorem podMid_left_aux {r : ℕ} (f : PodOddPair r ≃ ModWrightRhs r) (q : PodOddPair r)
    (hcast : r - (f q).1.1 = r - (f q).1.1) :
    f.symm ⟨⟨(f q).1.1, (f q).1.2⟩,
      ((evensEquivMultipleParts (f q).1.1).symm (evensEquivMultipleParts (f q).1.1 (f q).2.1),
        oddStaircaseOverlineEquivInt (r - (f q).1.1) (castOddStaircaseOverline hcast
          ((oddStaircaseOverlineEquivInt (r - (f q).1.1)).symm (f q).2.2)))⟩ = q := by
  have h1 : (⟨⟨(f q).1.1, (f q).1.2⟩,
      ((evensEquivMultipleParts (f q).1.1).symm (evensEquivMultipleParts (f q).1.1 (f q).2.1),
        oddStaircaseOverlineEquivInt (r - (f q).1.1) (castOddStaircaseOverline hcast
          ((oddStaircaseOverlineEquivInt (r - (f q).1.1)).symm (f q).2.2)))⟩ :
      ModWrightRhs r) = f q := by
    refine modWrightRhs_sigma_eq rfl
      (congrArg (fun π ↦ π.1.parts) ((evensEquivMultipleParts (f q).1.1).left_inv (f q).2.1)) ?_
    have hceq := castOddStaircaseOverline_eq hcast
      ((oddStaircaseOverlineEquivInt (r - (f q).1.1)).symm (f q).2.2)
    have hrl := congrArg Subtype.val
      ((oddStaircaseOverlineEquivInt (r - (f q).1.1)).apply_symm_apply (f q).2.2)
    rw [oddStaircaseOverlineEquivInt_apply, hceq.1, hceq.2.1]
    rwa [oddStaircaseOverlineEquivInt_apply] at hrl
  exact (congrArg f.symm h1).trans (f.left_inv q)

private theorem podMid_sigma_ext {n : ℕ}
    {e₁₁ e₁₂ : Fin (n + 1)} (he₁ : e₁₁.1 = e₁₂.1)
    {p₁₁ : MultipleParts 2 e₁₁.1} {p₁₂ : MultipleParts 2 e₁₂.1} (hp₁ : p₁₁.1.parts = p₁₂.1.parts)
    {e₂₁ : Fin (n - e₁₁.1 + 1)} {e₂₂ : Fin (n - e₁₂.1 + 1)} (he₂ : e₂₁.1 = e₂₂.1)
    {p₂₁ : MultipleParts 2 e₂₁.1} {p₂₂ : MultipleParts 2 e₂₂.1} (hp₂ : p₂₁.1.parts = p₂₂.1.parts)
    {q₁ : PodOddPair (n - e₁₁.1 - e₂₁.1)} {q₂ : PodOddPair (n - e₁₂.1 - e₂₂.1)}
    (hq : HEq q₁ q₂) :
    (⟨e₁₁, (p₁₁, ⟨e₂₁, (p₂₁, q₁)⟩)⟩ : PodPreTarget n) =
      ⟨e₁₂, (p₁₂, ⟨e₂₂, (p₂₂, q₂)⟩)⟩ := by
  obtain rfl : e₁₁ = e₁₂ := Fin.ext he₁
  obtain rfl : e₂₁ = e₂₂ := Fin.ext he₂
  exact congrArg (Sigma.mk e₁₁) (Prod.ext (MultipleParts.ext_parts hp₁)
    (congrArg (Sigma.mk e₂₁) (Prod.ext (MultipleParts.ext_parts hp₂) (eq_of_heq hq))))

private theorem tailFun_heq {Tail : Fin 1 → ℕ → Type*} {tw₁ tw₂ : Fin 1 → ℕ} (htw : tw₁ = tw₂)
    (f₁ : ∀ i : Fin 1, Tail i (tw₁ i)) (f₂ : ∀ i : Fin 1, Tail i (tw₂ i))
    (hf : HEq (f₁ 0) (f₂ 0)) : HEq f₁ f₂ := by
  subst htw
  exact heq_of_eq (funext fun i ↦ by obtain rfl : i = 0 := Fin.eq_zero i; exact eq_of_heq hf)

private abbrev ModWrightFun := ∀ r : ℕ, PodOddPair r ≃ ModWrightRhs r

private def podToFun (n : ℕ) (f : ModWrightFun) (s : PodPreTarget n) :
    VElement 2 1 V24PodTail n :=
  let e₁ := s.1.1; let e₂ := s.2.2.1.1
  let w := f (n - e₁ - e₂) s.2.2.2.2
  let e₃ := w.1.1
  { headWeights | 0 => e₁ | 1 => e₂ | 2 => e₃
    tailWeights := fun _ ↦ n - e₁ - e₂ - e₃
    sum_weights := by
      have h1 := Nat.lt_succ_iff.mp s.1.2; have h2 := Nat.lt_succ_iff.mp s.2.2.1.2
      have h3 := Nat.lt_succ_iff.mp w.1.2
      rw [Fin.sum_univ_three, Fin.sum_univ_one]; dsimp only; omega
    head
      | ⟨0, _⟩ => s.2.1
      | ⟨1, _⟩ => s.2.2.2.1
      | ⟨2, _⟩ => evensEquivMultipleParts e₃ w.2.1
    tail := fun _ ↦ (oddStaircaseOverlineEquivInt (n - e₁ - e₂ - e₃)).symm w.2.2 }

private def podInvFun (n : ℕ) (f : ModWrightFun) (v : VElement 2 1 V24PodTail n) :
    PodPreTarget n :=
  have hsum : v.headWeights 0 + v.headWeights 1 + v.headWeights 2 + v.tailWeights 0 = n := by
    have hw := v.sum_weights; rw [Fin.sum_univ_three, Fin.sum_univ_one] at hw; exact hw
  let e₁ : Fin (n + 1) := ⟨v.headWeights 0, by omega⟩
  let e₂ : Fin (n - e₁.1 + 1) := ⟨v.headWeights 1, by dsimp only [e₁]; omega⟩
  let r := n - e₁.1 - e₂.1
  let e₃ : Fin (r + 1) := ⟨v.headWeights 2, by dsimp only [r, e₁, e₂]; omega⟩
  let t : OddStaircaseOverline (r - e₃.1) :=
    castOddStaircaseOverline (by dsimp only [r, e₁, e₂, e₃]; omega) (v.tail 0)
  let u := (f r).symm
    ⟨e₃, ((evensEquivMultipleParts e₃.1).symm (v.head 2), oddStaircaseOverlineEquivInt _ t)⟩
  ⟨e₁, (v.head 0, ⟨e₂, (v.head 1, u)⟩)⟩

private theorem podLeft (n : ℕ) (f : ModWrightFun) (s : PodPreTarget n) :
    podInvFun n f (podToFun n f s) = s := by
  rcases s with ⟨e₁, p₁, e₂, p₂, q⟩
  refine podMid_sigma_ext rfl rfl rfl rfl
    (heq_of_eq (podMid_left_aux (f (n - e₁.1 - e₂.1)) q rfl))

private theorem podRight (n : ℕ) (f : ModWrightFun) (v : VElement 2 1 V24PodTail n) :
    podToFun n f (podInvFun n f v) = v := by
  have hsum : v.headWeights 0 + v.headWeights 1 + v.headWeights 2 + v.tailWeights 0 = n := by
    have hw := v.sum_weights; rw [Fin.sum_univ_three, Fin.sum_univ_one] at hw; exact hw
  let e₁ : Fin (n + 1) := ⟨v.headWeights 0, by omega⟩
  let e₂ : Fin (n - e₁.1 + 1) := ⟨v.headWeights 1, by dsimp only [e₁]; omega⟩
  let r := n - e₁.1 - e₂.1
  let e₃ : Fin (r + 1) := ⟨v.headWeights 2, by dsimp only [r, e₁, e₂]; omega⟩
  let t : OddStaircaseOverline (r - e₃.1) :=
    castOddStaircaseOverline (by dsimp only [r, e₁, e₂, e₃]; omega) (v.tail 0)
  let rhs : ModWrightRhs r :=
    ⟨e₃, ((evensEquivMultipleParts e₃.1).symm (v.head 2), oddStaircaseOverlineEquivInt _ t)⟩
  let w := f r ((f r).symm rhs)
  have happ : w = rhs := (f r).apply_symm_apply rhs
  have hhw : w.1.1 = v.headWeights 2 := congrArg (fun z ↦ z.1.1) happ
  have htw_eq : r - v.headWeights 2 = v.tailWeights 0 := by dsimp only [r, e₁, e₂]; omega
  refine VElement.eq_of_head_parts_eq (fun i ↦ ?_) ?_ ?_
  · rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with h | h | h
    · obtain rfl : i = 0 := Fin.ext h; rfl
    · obtain rfl : i = 1 := Fin.ext h; rfl
    · obtain rfl : i = 2 := Fin.ext h
      change (evensEquivMultipleParts w.1.1 w.2.1).1.parts = (v.head 2).1.parts
      rw [evensEquivMultipleParts_parts]
      exact (congrArg (fun z : ModWrightRhs r ↦ z.2.1.1.parts) happ).trans
        (congrArg (fun p ↦ p.1.parts) ((evensEquivMultipleParts e₃.1).apply_symm_apply _))
  · funext i; obtain rfl : i = 0 := Fin.eq_zero i
    change n - e₁.1 - e₂.1 - w.1.1 = v.tailWeights 0; rw [hhw]; exact htw_eq
  · have htw : (fun _ : Fin 1 ↦ n - e₁.1 - e₂.1 - w.1.1) = v.tailWeights := funext fun i ↦ by
      obtain rfl : i = 0 := Fin.eq_zero i; rw [hhw]; exact htw_eq
    have hgen : ∀ z (hz : z = rhs),
        HEq ((oddStaircaseOverlineEquivInt _).symm z.2.2) (v.tail 0) := fun z hz ↦ by
      subst hz; dsimp only [rhs]; rw [(oddStaircaseOverlineEquivInt _).symm_apply_apply t]
      exact (castOddStaircaseOverline_eq (by dsimp only [r, e₁, e₂, e₃]; omega) (v.tail 0)).2.2
    exact tailFun_heq htw _ v.tail (hgen w happ)

/-- Equivalence applying `modifiedWrightEquiv` on the odd-distinct bipartition and assembling
into `VElement 2 1 V24PodTail n`. -/
def podMidToV (n : ℕ) :
    (Σ e₁ : Fin (n + 1), MultipleParts 2 e₁.1 ×
      Σ e₂ : Fin (n - e₁.1 + 1), MultipleParts 2 e₂.1 ×
        (Σ o : Fin (n - e₁.1 - e₂.1 + 1),
          { d₁ // d₁ ∈ Nat.Partition.oddDistincts o.1 } ×
            { d₂ // d₂ ∈ Nat.Partition.oddDistincts (n - e₁.1 - e₂.1 - o.1) })) ≃
      VElement 2 1 V24PodTail n where
  toFun := podToFun n modifiedWrightEquiv
  invFun := podInvFun n modifiedWrightEquiv
  left_inv := podLeft n modifiedWrightEquiv
  right_inv := podRight n modifiedWrightEquiv

/-- The bijection $\Lambda_{pod} : \mathcal{POD}_{-2}^n \to V_{2,4}^n$, splitting off the even
parts of both components into $\lambda^{(1)}$ and $\lambda^{(2)}$ and applying the modified Wright
bijection `modifiedWrightEquiv` to the odd parts to obtain $\lambda^{(3)}$ and
$\lambda^{(4)} \in \mathcal{S}_{t\text{-odd}}$. -/
def lambdaPodEquiv (n : ℕ) : PodPair n ≃ VElement 2 1 V24PodTail n :=
  (podPreEquiv n).trans (podMidToV n)

private theorem halfParts_filter_even (k : ℕ) (p : { p // p ∈ Nat.Partition.oddDistinctParts k }) :
    ((Equiv.sigmaCongrRight fun o : { o : Fin (k + 1) // Even (k - o.1) } ↦
        Equiv.prodCongr (Equiv.refl _) (partitionHalfEquivMultipleParts (k - o.1.1) o.2))
      (Nat.Partition.oddDistinctPartsEquiv k p)).2.2.1.parts = p.1.parts.filter Even := by
  have h1 : ∀ (ox : Σ o : { o : Fin (k + 1) // Even (k - o.1) },
      { d // d ∈ Nat.Partition.oddDistincts o.1.1 } × Nat.Partition ((k - o.1.1) / 2)),
      ((Equiv.sigmaCongrRight fun o : { o : Fin (k + 1) // Even (k - o.1) } ↦
          Equiv.prodCongr (Equiv.refl _) (partitionHalfEquivMultipleParts (k - o.1.1) o.2))
        ox).2.2.1.parts = ox.2.2.parts.map (2 * ·) := fun ox ↦ by
    rcases ox with ⟨o, d, q⟩
    rw [Equiv.sigmaCongrRight_apply, Equiv.prodCongr_apply, Prod.map_apply,
      partitionHalfEquivMultipleParts_parts]
  rw [h1, Nat.Partition.oddDistinctPartsEquiv_apply_snd_snd_parts, Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id' (p.1.parts.filter Even)]
  refine Multiset.map_congr rfl fun a ha ↦ ?_
  change 2 * (a / 2) = a; obtain ⟨m, rfl⟩ := (Multiset.mem_filter.mp ha).2; omega

private theorem podPreEquiv_fst_parts (n : ℕ) (x : PodPair n) :
    ((podPreEquiv n x).2.1).1.parts = x.2.1.1.parts.filter Even := by
  have h1 : ∀ s : PodPair n, ((podPreEquiv n s).2.1).1.parts =
      ((Equiv.sigmaCongrRight fun o : { o : Fin (s.1.1 + 1) // Even (s.1.1 - o.1) } ↦
        Equiv.prodCongr (Equiv.refl _) (partitionHalfEquivMultipleParts (s.1.1 - o.1.1) o.2))
        (Nat.Partition.oddDistinctPartsEquiv s.1.1 s.2.1)).2.2.1.parts := fun _ ↦ rfl
  rw [h1]; exact halfParts_filter_even x.1.1 x.2.1

private theorem podPreEquiv_snd_parts (n : ℕ) (x : PodPair n) :
    ((podPreEquiv n x).2.2.2.1).1.parts = x.2.2.1.parts.filter Even := by
  have h1 : ∀ s : PodPair n, ((podPreEquiv n s).2.2.2.1).1.parts =
      ((Equiv.sigmaCongrRight fun o : { o : Fin (n - s.1.1 + 1) // Even (n - s.1.1 - o.1) } ↦
        Equiv.prodCongr (Equiv.refl _)
          (partitionHalfEquivMultipleParts (n - s.1.1 - o.1.1) o.2))
        (Nat.Partition.oddDistinctPartsEquiv (n - s.1.1) s.2.2)).2.2.1.parts := fun _ ↦ rfl
  rw [h1]; exact halfParts_filter_even (n - x.1.1) x.2.2

/-- Parts of the first head component of `lambdaPodEquiv n x` are the even parts of `x.2.1`. -/
@[simp, grind =]
theorem lambdaPodEquiv_head_zero_parts (n : ℕ) (x : PodPair n) :
    ((lambdaPodEquiv n x).head 0).1.parts = x.2.1.1.parts.filter Even := by
  have h : ∀ s : PodPreTarget n, ((podMidToV n s).head 0).1.parts = s.2.1.1.parts := fun _ ↦ rfl
  rw [lambdaPodEquiv, Equiv.trans_apply, h, podPreEquiv_fst_parts]

/-- Parts of the second head component of `lambdaPodEquiv n x` are the even parts of `x.2.2`. -/
@[simp, grind =]
theorem lambdaPodEquiv_head_one_parts (n : ℕ) (x : PodPair n) :
    ((lambdaPodEquiv n x).head 1).1.parts = x.2.2.1.parts.filter Even := by
  have h : ∀ s : PodPreTarget n, ((podMidToV n s).head 1).1.parts = s.2.2.2.1.1.parts :=
    fun _ ↦ rfl
  rw [lambdaPodEquiv, Equiv.trans_apply, h, podPreEquiv_snd_parts]

/-- Evaluation of `head 2` and `tail 0` under `lambdaPodEquiv` in terms of `modifiedWrightEquiv`
applied to the odd-part bipartition `(d₁, d₂)`. -/
theorem lambdaPodEquiv_head_two_and_tail {n r o : ℕ} (x : PodPair n)
    (hr : (x.2.1.1.parts.filter Even).sum + (x.2.2.1.parts.filter Even).sum + r = n)
    (ho : o ≤ r) (d₁ : { d // d ∈ Nat.Partition.oddDistincts o })
    (d₂ : { d // d ∈ Nat.Partition.oddDistincts (r - o) })
    (hd₁ : d₁.1.parts = x.2.1.1.parts.filter (¬ Even ·))
    (hd₂ : d₂.1.parts = x.2.2.1.parts.filter (¬ Even ·)) :
    let w := modifiedWrightEquiv r ⟨⟨o, Nat.lt_succ_of_le ho⟩, (d₁, d₂)⟩
    ((lambdaPodEquiv n x).head 2).1.parts = w.2.1.1.parts ∧
      ((lambdaPodEquiv n x).tail 0).1.1.parts = oddStaircaseParts w.2.2.1.natAbs ∧
      ((lambdaPodEquiv n x).tail 0).1.2 = if w.2.2.1 < 0 then {1} else ∅ := by
  have hodd₁ : (podPreEquiv n x).2.2.2.2.2.1.1.parts = x.2.1.1.parts.filter (¬ Even ·) := by
    have h1 : ∀ s : PodPair n, (podPreEquiv n s).2.2.2.2.2.1.1.parts =
        (Nat.Partition.oddDistinctPartsEquiv s.1.1 s.2.1).2.1.1.parts := fun _ ↦ rfl
    rw [h1]; exact Nat.Partition.oddDistinctPartsEquiv_apply_snd_fst_parts x.1.1 x.2.1
  have hodd₂ : (podPreEquiv n x).2.2.2.2.2.2.1.parts = x.2.2.1.parts.filter (¬ Even ·) := by
    have h2 : ∀ s : PodPair n, (podPreEquiv n s).2.2.2.2.2.2.1.parts =
        (Nat.Partition.oddDistinctPartsEquiv (n - s.1.1) s.2.2).2.1.1.parts :=
      fun s ↦ castOddDistincts_parts _ (Nat.Partition.oddDistinctPartsEquiv (n - s.1.1) s.2.2).2.1
    rw [h2]; exact Nat.Partition.oddDistinctPartsEquiv_apply_snd_fst_parts (n - x.1.1) x.2.2
  have hs1 : (podPreEquiv n x).1.1 = (x.2.1.1.parts.filter Even).sum := by
    have hp := (podPreEquiv n x).2.1.1.parts_sum; rw [podPreEquiv_fst_parts] at hp; exact hp.symm
  have hs2 : (podPreEquiv n x).2.2.1.1 = (x.2.2.1.parts.filter Even).sum := by
    have hp := (podPreEquiv n x).2.2.2.1.1.parts_sum
    rw [podPreEquiv_snd_parts] at hp; exact hp.symm
  have hr' : n - (podPreEquiv n x).1.1 - (podPreEquiv n x).2.2.1.1 = r := by omega
  have hd₁_s : (podPreEquiv n x).2.2.2.2.2.1.1.parts = d₁.1.parts := hodd₁.trans hd₁.symm
  have hd₂_s : (podPreEquiv n x).2.2.2.2.2.2.1.parts = d₂.1.parts := hodd₂.trans hd₂.symm
  have ho_s : (podPreEquiv n x).2.2.2.2.1.1 = o := by
    rw [← (podPreEquiv n x).2.2.2.2.2.1.1.parts_sum, hd₁_s, d₁.1.parts_sum]
  have hmod : ∀ {r₁ r₂ : ℕ} (hr : r₁ = r₂) (q₁ : PodOddPair r₁) (q₂ : PodOddPair r₂),
      q₁.1.1 = q₂.1.1 → q₁.2.1.1.parts = q₂.2.1.1.parts → q₁.2.2.1.parts = q₂.2.2.1.parts →
      (modifiedWrightEquiv r₁ q₁).2.1.1.parts = (modifiedWrightEquiv r₂ q₂).2.1.1.parts ∧
        (modifiedWrightEquiv r₁ q₁).2.2.1 = (modifiedWrightEquiv r₂ q₂).2.2.1 := by
    rintro r₁ r₂ rfl ⟨⟨o₁, _⟩, ⟨a₁, _⟩, ⟨b₁, _⟩⟩ ⟨⟨o₂, _⟩, ⟨a₂, _⟩, ⟨b₂, _⟩⟩ h₁ h₂ h₃
    dsimp only at h₁ h₂ h₃; subst h₁
    obtain rfl : a₁ = a₂ := Nat.Partition.ext h₂; obtain rfl : b₁ = b₂ := Nat.Partition.ext h₃
    exact ⟨rfl, rfl⟩
  obtain ⟨hw1, hw2⟩ := hmod hr' (podPreEquiv n x).2.2.2.2
    ⟨⟨o, Nat.lt_succ_of_le ho⟩, (d₁, d₂)⟩ ho_s hd₁_s hd₂_s
  refine ⟨(evensEquivMultipleParts_parts _ _).trans hw1, ?_, ?_⟩
  · exact (oddStaircaseOverlineEquivInt_symm_parts _ _).trans (by rw [hw2])
  · exact (oddStaircaseOverlineEquivInt_symm_overline _ _).trans (by rw [hw2])

/-- Every element of $V_{2,4}^N$ with tail in $\mathcal{S}_{t\text{-odd}}$ has tail weight not
congruent to `2` modulo `3`. -/
theorem v24PodTail_sum_mod_three_ne_two (N : ℕ) (v : VElement 2 1 V24PodTail N) :
    (∑ i : Fin 1, v.tailWeights i) % 3 ≠ 2 % 3 := by
  rw [Fin.sum_univ_one]; exact mod_three_ne_two_of_oddStaircaseOverline (v.tail 0)

/-- Orbit decomposition of $\mathcal{POD}_{-2}^{3n+2}$ into `3`-element orbits with pairwise
distinct $V_R$-ranks modulo `3`. -/
theorem pod_pair_orbits_mod_three (n : ℕ) :
    ∃ P : Finpartition (Finset.univ : Finset (PodPair (3 * n + 2))),
      ∃ T : PodPair (3 * n + 2) ≃ PodPair (3 * n + 2),
        (∀ x, T (T (T x)) = x) ∧
        P.parts.card = Fintype.card (PodPair (3 * n + 2)) / 3 ∧
        ∀ O ∈ P.parts, O.card = 3 ∧
          (O.image (fun x ↦ (vrRank (lambdaPodEquiv (3 * n + 2)) x : ZMod 3))).card = 3 ∧
          ∀ x ∈ O, O = {x, T x, T (T x)} :=
  hlw_zz_orbits (lambdaPodEquiv (3 * n + 2)) v24PodTail_sum_mod_three_ne_two

/-- Ramanujan-type congruence $pod_{-2}(3n + 2) \equiv 0 \pmod{3}$. -/
theorem pod_pair_congruence_mod_three (n : ℕ) :
    3 ∣ Fintype.card (PodPair (3 * n + 2)) :=
  hlw_zz_congruence (lambdaPodEquiv (3 * n + 2)) v24PodTail_sum_mod_three_ne_two

/-- Residue form of `pod_pair_congruence_mod_three`. -/
theorem pod_pair_congruence_mod_three_mod (n : ℕ) :
    Fintype.card (PodPair (3 * n + 2)) % 3 = 0 :=
  hlw_zz_congruence_mod (lambdaPodEquiv (3 * n + 2)) v24PodTail_sum_mod_three_ne_two

/-- Equidistribution of the $V_R$-rank modulo `3` on $\mathcal{POD}_{-2}^{3n+2}$. -/
theorem pod_pair_equidistribution_mod_three (n : ℕ) (c : ZMod 3) :
    Fintype.card { x : PodPair (3 * n + 2) //
        (vrRank (lambdaPodEquiv (3 * n + 2)) x : ZMod 3) = c } =
      Fintype.card (PodPair (3 * n + 2)) / 3 :=
  hlw_zz_equidistribution (lambdaPodEquiv (3 * n + 2)) v24PodTail_sum_mod_three_ne_two c

end Papers.arxiv_2103_02135
