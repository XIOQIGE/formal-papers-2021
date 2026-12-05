module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Omar A. Garcia (Omar Aceval), Paige Beidelman, Jieqi Di, James Hammer, Mitchel O'Connor,
Caitlin Owens, and Yewen Sun, "Distance in Latin Squares", arXiv:2107.06437,
https://arxiv.org/abs/2107.06437. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2107_06437.Defs

import Mathlib.Tactic.Ring

/-!
# Generalized Algorithm, Inner Distance Formula, Isotopy to Circulants, and Examples

Formalization of the generalized construction for Latin squares of prescribed inner distance, its
Latinity proof, its inner-distance lower bound and exact repaired formula (together with
counterexamples to the unguarded 4-term minimum formula), isotopy to the canonical circulant
Latin square, and the order-`6`, `9`, and `10` concrete witnesses from Omar A. Garcia
(Omar Aceval), Paige Beidelman, Jieqi Di, James Hammer, Mitchel O'Connor, Caitlin Owens, and
Yewen Sun, *Distance in Latin Squares* (`arXiv:2107.06437`,
`main.tex`, `lines 209–321`, `382–396`).

## Main declarations

* `genAlgoBandLen`, `genAlgoStackLen`, `two_le_genAlgoBandLen`, `two_le_genAlgoStackLen`: band
  length `R = n / gcd(n, |r|)` and stack length `C = n / gcd(n, |c|)`.
* `genAlgoEntry`, `genAlgoEntry_one_based`, `isLatinSquare_genAlgoEntry`, `genAlgoSquare`:
  generalized algorithm table and bundled `LatinSquare (Fin n)`.
* `le_innerDist_genAlgoSquare`, `innerDist_genAlgoSquare_eq`,
  `not_innerDist_genAlgoSquare_naive_fin3`, `not_innerDist_genAlgoSquare_naive_fin5`:
  inner-distance lower bound, exact repaired formula, and counterexamples to the unguarded 4-term
  minimum.
* `genAlgoSquare_isotopic_circulant`: isotopy of every generalized algorithm Latin square to
  `circulantSquare n`.
* `fig3Square`, `fig3Square_innerDist_eq_two`, `not_isCirculant_fig3Square`, `fig4Square`,
  `fig4Square_innerDist_eq_four`, `fig5Square`, `fig5Square_innerDist_eq_four`: concrete `6 × 6`,
  `9 × 9`, and `10 × 10` witnesses.

## Source correspondence

`main.tex`: Algorithm 2.2,
Theorem 2.3 (`lines 217–234`), Corollary 2.4, Figures 3–5, Theorem 2.9 (`lines 384–393`).

## Formalization Notes

Corollary 2.4 states the inner distance of a Latin square from
Algorithm 2.2 as the unguarded minimum of `±r, ±c, ±(r + α), ±(c + β) (mod n)`. When
`gcd(n, |r|) = 1` (so `R = n` and every pair of vertically adjacent cells lies in the same band),
`r + α` never occurs as a vertical adjacent difference; likewise when `gcd(n, |c|) = 1` (so
`C = n` and every pair of horizontally adjacent cells lies in the same stack), `c + β` never
occurs. The terms `±(r + α)` and `±(c + β)` contribute only when `1 < gcd(n, |r|)` and
`1 < gcd(n, |c|)`, respectively (`innerDist_genAlgoSquare_eq`). Counterexamples satisfying all
hypotheses of Algorithm 2.2 (`1 ≤ r, c ≤ n - 1`, `gcd(|α|, |r|) = gcd(|β|, |c|) = 1`) are given
in `not_innerDist_genAlgoSquare_naive_fin3` and `not_innerDist_genAlgoSquare_naive_fin5`.
-/

@[expose] public section

namespace Papers.arxiv_2107_06437

open LatinSquare

/-! ### Band and Stack Lengths -/

section BandStackLen

private lemma div_gcd_pos {n : ℕ} (hn : 0 < n) (k : ℤ) : 0 < n / Nat.gcd n k.natAbs :=
  Nat.div_pos (Nat.gcd_le_left _ hn) (Nat.gcd_pos_of_pos_left _ hn)

private lemma two_le_div_gcd {n : ℕ} {k : ℤ} (hk1 : 1 ≤ k) (hkn : k < n) :
    2 ≤ n / Nat.gcd n k.natAbs := by
  have hkpos : 0 < k.natAbs := by omega
  have hlt : Nat.gcd n k.natAbs < n :=
    lt_of_le_of_lt (Nat.gcd_le_right _ hkpos) (by omega)
  have hmul : (n / Nat.gcd n k.natAbs) * Nat.gcd n k.natAbs = n :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left n k.natAbs)
  have hpos : 0 < n / Nat.gcd n k.natAbs := div_gcd_pos (by omega) k
  by_contra hle
  have h1 : n / Nat.gcd n k.natAbs = 1 := by omega
  rw [h1, one_mul] at hmul
  omega

/-- The band length `R = n / gcd(n, |r|)` of the generalized algorithm. -/
def genAlgoBandLen (n : ℕ) (r : ℤ) : ℕ := n / Nat.gcd n r.natAbs

/-- Definitional unfolding of `LatinSquare.genAlgoBandLen`. -/
lemma genAlgoBandLen_def (n : ℕ) (r : ℤ) :
    genAlgoBandLen n r = n / Nat.gcd n r.natAbs := rfl

/-- Negating `r` does not change `genAlgoBandLen n r`. -/
@[simp] lemma genAlgoBandLen_neg (n : ℕ) (r : ℤ) :
    genAlgoBandLen n (-r) = genAlgoBandLen n r := by
  simp [genAlgoBandLen_def, Int.natAbs_neg]

/-- The band length at order `0` is `0`. -/
@[simp] lemma genAlgoBandLen_zero_left (r : ℤ) : genAlgoBandLen 0 r = 0 := by
  simp [genAlgoBandLen_def]

/-- For nonzero `n`, the band length for row increment `0` is `1`. -/
@[simp] lemma genAlgoBandLen_zero_right (n : ℕ) [NeZero n] : genAlgoBandLen n 0 = 1 := by
  simp [genAlgoBandLen_def, Nat.div_self (NeZero.pos n)]

/-- For row increment `1`, the band length equals `n`. -/
@[simp] lemma genAlgoBandLen_one (n : ℕ) : genAlgoBandLen n 1 = n := by
  simp [genAlgoBandLen_def]

/-- For row increment `-1`, the band length equals `n`. -/
lemma genAlgoBandLen_neg_one (n : ℕ) : genAlgoBandLen n (-1) = n := by
  simp [genAlgoBandLen_def]

/-- For positive order `n`, `genAlgoBandLen n r` is positive. -/
lemma genAlgoBandLen_pos {n : ℕ} (hn : 0 < n) (r : ℤ) : 0 < genAlgoBandLen n r :=
  div_gcd_pos hn r

/-- Product relation `genAlgoBandLen n r * gcd(n, |r|) = n`. -/
lemma genAlgoBandLen_mul_gcd (n : ℕ) (r : ℤ) :
    genAlgoBandLen n r * Nat.gcd n r.natAbs = n :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left n r.natAbs)

/-- When `n` and `|r|` are coprime, `genAlgoBandLen n r = n`. -/
lemma genAlgoBandLen_eq_self_of_coprime (n : ℕ) {r : ℤ} (hr : Nat.Coprime n r.natAbs) :
    genAlgoBandLen n r = n := by
  rw [genAlgoBandLen_def, hr.gcd_eq_one, Nat.div_one]

/-- When `1 ≤ r < n`, each band has at least `2` rows (`genAlgoBandLen n r ≥ 2`). -/
theorem two_le_genAlgoBandLen {n : ℕ} {r : ℤ} (hr1 : 1 ≤ r) (hrn : r < n) :
    2 ≤ genAlgoBandLen n r :=
  two_le_div_gcd hr1 hrn

/-- The stack length `C = n / gcd(n, |c|)` of the generalized algorithm. -/
def genAlgoStackLen (n : ℕ) (c : ℤ) : ℕ := n / Nat.gcd n c.natAbs

/-- Definitional unfolding of `LatinSquare.genAlgoStackLen`. -/
lemma genAlgoStackLen_def (n : ℕ) (c : ℤ) :
    genAlgoStackLen n c = n / Nat.gcd n c.natAbs := rfl

/-- Negating `c` does not change `genAlgoStackLen n c`. -/
@[simp] lemma genAlgoStackLen_neg (n : ℕ) (c : ℤ) :
    genAlgoStackLen n (-c) = genAlgoStackLen n c := by
  simp [genAlgoStackLen_def, Int.natAbs_neg]

/-- The stack length at order `0` is `0`. -/
@[simp] lemma genAlgoStackLen_zero_left (c : ℤ) : genAlgoStackLen 0 c = 0 := by
  simp [genAlgoStackLen_def]

/-- For nonzero `n`, the stack length for column increment `0` is `1`. -/
@[simp] lemma genAlgoStackLen_zero_right (n : ℕ) [NeZero n] : genAlgoStackLen n 0 = 1 := by
  simp [genAlgoStackLen_def, Nat.div_self (NeZero.pos n)]

/-- For column increment `1`, the stack length equals `n`. -/
@[simp] lemma genAlgoStackLen_one (n : ℕ) : genAlgoStackLen n 1 = n := by
  simp [genAlgoStackLen_def]

/-- For column increment `-1`, the stack length equals `n`. -/
lemma genAlgoStackLen_neg_one (n : ℕ) : genAlgoStackLen n (-1) = n := by
  simp [genAlgoStackLen_def]

/-- For positive order `n`, `genAlgoStackLen n c` is positive. -/
lemma genAlgoStackLen_pos {n : ℕ} (hn : 0 < n) (c : ℤ) : 0 < genAlgoStackLen n c :=
  div_gcd_pos hn c

/-- Product relation `genAlgoStackLen n c * gcd(n, |c|) = n`. -/
lemma genAlgoStackLen_mul_gcd (n : ℕ) (c : ℤ) :
    genAlgoStackLen n c * Nat.gcd n c.natAbs = n :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left n c.natAbs)

/-- When `n` and `|c|` are coprime, `genAlgoStackLen n c = n`. -/
lemma genAlgoStackLen_eq_self_of_coprime (n : ℕ) {c : ℤ} (hc : Nat.Coprime n c.natAbs) :
    genAlgoStackLen n c = n := by
  rw [genAlgoStackLen_def, hc.gcd_eq_one, Nat.div_one]

/-- When `1 ≤ c < n`, each stack has at least `2` columns (`genAlgoStackLen n c ≥ 2`). -/
theorem two_le_genAlgoStackLen {n : ℕ} {c : ℤ} (hc1 : 1 ≤ c) (hcn : c < n) :
    2 ≤ genAlgoStackLen n c :=
  two_le_div_gcd hc1 hcn

end BandStackLen

/-! ### Generalized Algorithm Table and Bundled Latin Square -/

section GeneralizedAlgorithm

/-- The `(i, j)`-entry of the generalized algorithm array of order `n` with increments `r, c` and
band/stack offsets `α, β`. -/
def genAlgoEntry (n : ℕ) [NeZero n] (r c α β : ℤ) (i j : Fin n) : Fin n :=
  zmodToFin n
    (((i.val : ℤ) * r + (j.val : ℤ) * c +
      α * ((i.val / genAlgoBandLen n r : ℕ) : ℤ) +
      β * ((j.val / genAlgoStackLen n c : ℕ) : ℤ) : ℤ) : ZMod n)

/-- Definitional unfolding of `LatinSquare.genAlgoEntry`. -/
lemma genAlgoEntry_def (n : ℕ) [NeZero n] (r c α β : ℤ) (i j : Fin n) :
    genAlgoEntry n r c α β i j =
      zmodToFin n
        (((i.val : ℤ) * r + (j.val : ℤ) * c +
          α * ((i.val / genAlgoBandLen n r : ℕ) : ℤ) +
          β * ((j.val / genAlgoStackLen n c : ℕ) : ℤ) : ℤ) : ZMod n) := rfl

/-- Evaluating `genAlgoEntry n r c α β` at `(i, j)`. -/
@[simp, grind =] lemma genAlgoEntry_apply (n : ℕ) [NeZero n] (r c α β : ℤ) (i j : Fin n) :
    genAlgoEntry n r c α β i j =
      zmodToFin n
        (((i.val : ℤ) * r + (j.val : ℤ) * c +
          α * ((i.val / genAlgoBandLen n r : ℕ) : ℤ) +
          β * ((j.val / genAlgoStackLen n c : ℕ) : ℤ) : ℤ) : ZMod n) := rfl

/-- One-based modular congruence for `genAlgoEntry n r c α β i j`: its `1`-based symbol
`m_{i,j} = entry + 1` satisfies `m_{i,j} ≡ 1 + i·r + j·c + α⌊i/R⌋ + β⌊j/C⌋ [ZMOD n]`. -/
theorem genAlgoEntry_one_based (n : ℕ) [NeZero n] (r c α β : ℤ) (i j : Fin n) :
    ((genAlgoEntry n r c α β i j).val : ℤ) + 1 ≡
      1 + (i.val : ℤ) * r + (j.val : ℤ) * c +
        α * ((i.val / genAlgoBandLen n r : ℕ) : ℤ) +
        β * ((j.val / genAlgoStackLen n c : ℕ) : ℤ) [ZMOD n] := by
  have hz : (((genAlgoEntry n r c α β i j).val : ℤ) : ZMod n) =
      (((i.val : ℤ) * r + (j.val : ℤ) * c +
        α * ((i.val / genAlgoBandLen n r : ℕ) : ℤ) +
        β * ((j.val / genAlgoStackLen n c : ℕ) : ℤ) : ℤ) : ZMod n) := by
    have h := congrArg (finToZMod n) (genAlgoEntry_def n r c α β i j)
    rw [finToZMod_apply, finToZMod_zmodToFin] at h
    push_cast at h ⊢
    exact h
  rw [ZMod.intCast_eq_intCast_iff] at hz
  simpa [add_comm, add_left_comm, add_assoc] using hz.add_left 1

private def algoLine (n : ℕ) (k δ : ℤ) (i : Fin n) : ZMod n :=
  (((i.val : ℤ) * k + δ * ((i.val / genAlgoBandLen n k : ℕ) : ℤ) : ℤ) : ZMod n)

private lemma genAlgoEntry_eq_zmodToFin_add (n : ℕ) [NeZero n] (r c α β : ℤ) (i j : Fin n) :
    genAlgoEntry n r c α β i j = zmodToFin n (algoLine n r α i + algoLine n c β j) := by
  rw [genAlgoEntry_def]
  congr 1
  simp only [algoLine, genAlgoStackLen_def, genAlgoBandLen_def]
  push_cast
  ring

private lemma algoLine_bijective (n : ℕ) [NeZero n] (k δ : ℤ)
    (hδ : Nat.Coprime δ.natAbs k.natAbs) : Function.Bijective (algoLine n k δ) := by
  refine (Fintype.bijective_iff_injective_and_card (algoLine n k δ)).mpr ⟨?_, by simp⟩
  intro i₁ i₂ hi
  have hR_pos : 0 < genAlgoBandLen n k := genAlgoBandLen_pos (NeZero.pos n) k
  have hRg : genAlgoBandLen n k * Nat.gcd n k.natAbs = n := genAlgoBandLen_mul_gcd n k
  have hq₁ : i₁.val / genAlgoBandLen n k < Nat.gcd n k.natAbs :=
    Nat.div_lt_of_lt_mul (hRg.symm ▸ i₁.isLt)
  have hq₂ : i₂.val / genAlgoBandLen n k < Nat.gcd n k.natAbs :=
    Nat.div_lt_of_lt_mul (hRg.symm ▸ i₂.isLt)
  have hcon : k * ((i₁.val : ℤ) - i₂.val) ≡
      δ * (((i₂.val / genAlgoBandLen n k : ℕ) : ℤ) -
        (i₁.val / genAlgoBandLen n k : ℕ)) [ZMOD n] := by
    simp only [algoLine, ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd] at hi ⊢
    convert hi using 1
    ring
  have hdvd : (Nat.gcd n k.natAbs : ℤ) ∣
      δ * (((i₂.val / genAlgoBandLen n k : ℕ) : ℤ) -
        (i₁.val / genAlgoBandLen n k : ℕ)) := by
    have hgcd := gcd_dvd_of_mul_modEq hcon
    rwa [show (Int.gcd (n : ℤ) k : ℤ) = (Nat.gcd n k.natAbs : ℤ) from by
      change ((Nat.gcd (n : ℤ).natAbs k.natAbs : ℕ) : ℤ) = _
      rw [Int.natAbs_natCast]] at hgcd
  have hnat : Nat.gcd n k.natAbs ∣
      δ.natAbs * (((i₂.val / genAlgoBandLen n k : ℕ) : ℤ) -
        (i₁.val / genAlgoBandLen n k : ℕ)).natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.ofNat_dvd_left.mp hdvd
  have hcop : Nat.Coprime (Nat.gcd n k.natAbs) δ.natAbs :=
    (hδ.coprime_dvd_right (Nat.gcd_dvd_right n k.natAbs)).symm
  have hdvd_q : Nat.gcd n k.natAbs ∣
      (((i₂.val / genAlgoBandLen n k : ℕ) : ℤ) -
        (i₁.val / genAlgoBandLen n k : ℕ)).natAbs :=
    hcop.dvd_of_dvd_mul_left hnat
  have hq_abs :
      (((i₂.val / genAlgoBandLen n k : ℕ) : ℤ) -
        (i₁.val / genAlgoBandLen n k : ℕ)).natAbs < Nat.gcd n k.natAbs :=
    (by omega : ∀ a b c : ℕ, a < c → b < c → ((b : ℤ) - a).natAbs < c) _ _ _ hq₁ hq₂
  have hq_eq : i₁.val / genAlgoBandLen n k = i₂.val / genAlgoBandLen n k := by
    have h0 := Nat.eq_zero_of_dvd_of_lt hdvd_q hq_abs
    omega
  have hcon0 : k * ((i₁.val : ℤ) - i₂.val) ≡ 0 [ZMOD n] := by
    simpa [hq_eq, sub_self, mul_zero] using hcon
  have hdvd_R : genAlgoBandLen n k ∣ ((i₁.val : ℤ) - i₂.val).natAbs := by
    have hdiv := div_gcd_dvd_of_mul_modEq_zero (NeZero.pos n) hcon0
    rw [show n / Int.gcd (n : ℤ) k = genAlgoBandLen n k from by
      change n / Nat.gcd (n : ℤ).natAbs k.natAbs = genAlgoBandLen n k
      rw [Int.natAbs_natCast, genAlgoBandLen_def]] at hdiv
    exact Int.ofNat_dvd_left.mp hdiv
  have hdiff : (i₁.val : ℤ) - i₂.val =
      (i₁.val % genAlgoBandLen n k : ℤ) - (i₂.val % genAlgoBandLen n k : ℤ) := by
    have h1 : (i₁.val : ℤ) =
        ((genAlgoBandLen n k * (i₂.val / genAlgoBandLen n k) +
          i₁.val % genAlgoBandLen n k : ℕ) : ℤ) := by
      rw [← hq_eq, Nat.div_add_mod]
    have h2 : (i₂.val : ℤ) =
        ((genAlgoBandLen n k * (i₂.val / genAlgoBandLen n k) +
          i₂.val % genAlgoBandLen n k : ℕ) : ℤ) := by
      rw [Nat.div_add_mod]
    conv_lhs => rw [h1, h2]
    push_cast
    ring
  have hr_abs : ((i₁.val : ℤ) - i₂.val).natAbs < genAlgoBandLen n k := by
    rw [hdiff]
    exact (by omega : ∀ a b c : ℕ, a < c → b < c → ((a : ℤ) - b).natAbs < c) _ _ _
      (Nat.mod_lt i₁.val hR_pos) (Nat.mod_lt i₂.val hR_pos)
  exact Fin.ext (by
    have h0 := Nat.eq_zero_of_dvd_of_lt hdvd_R hr_abs
    omega)

/-- The table `genAlgoEntry n r c α β` is a Latin square whenever `|α|` is coprime to `|r|` and
`|β|` is coprime to `|c|` (holding for all `r, c : ℤ`, in particular when `1 ≤ r, c ≤ n - 1`). -/
theorem isLatinSquare_genAlgoEntry (n : ℕ) [NeZero n] (r c α β : ℤ)
    (hα : Nat.Coprime α.natAbs r.natAbs) (hβ : Nat.Coprime β.natAbs c.natAbs) :
    IsLatinSquare (genAlgoEntry n r c α β) := by
  rw [isLatinSquare_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [show genAlgoEntry n r c α β i =
        (zmodToFin n) ∘ (algoLine n r α i + ·) ∘ algoLine n c β by
      funext j; exact genAlgoEntry_eq_zmodToFin_add n r c α β i j]
    exact (zmodToFin n).bijective.comp
      ((Equiv.addLeft _).bijective.comp (algoLine_bijective n c β hβ))
  · rw [show (fun i ↦ genAlgoEntry n r c α β i j) =
        (zmodToFin n) ∘ (· + algoLine n c β j) ∘ algoLine n r α by
      funext i; exact genAlgoEntry_eq_zmodToFin_add n r c α β i j]
    exact (zmodToFin n).bijective.comp
      ((Equiv.addRight _).bijective.comp (algoLine_bijective n r α hα))

/-- Bundled Latin square of order `n` produced by the generalized algorithm with increments `r, c`
and offsets `α, β` satisfying `gcd(|α|, |r|) = 1` and `gcd(|β|, |c|) = 1`. -/
def genAlgoSquare (n : ℕ) [NeZero n] (r c α β : ℤ)
    (hα : Nat.Coprime α.natAbs r.natAbs) (hβ : Nat.Coprime β.natAbs c.natAbs) :
    LatinSquare (Fin n) where
  toFun := genAlgoEntry n r c α β
  row_bijective := (isLatinSquare_iff.mp (isLatinSquare_genAlgoEntry n r c α β hα hβ)).1
  col_bijective := (isLatinSquare_iff.mp (isLatinSquare_genAlgoEntry n r c α β hα hβ)).2

/-- Definitional unfolding of `LatinSquare.genAlgoSquare`. -/
lemma genAlgoSquare_def (n : ℕ) [NeZero n] (r c α β : ℤ)
    (hα : Nat.Coprime α.natAbs r.natAbs) (hβ : Nat.Coprime β.natAbs c.natAbs) :
    genAlgoSquare n r c α β hα hβ =
      ⟨genAlgoEntry n r c α β,
        (genAlgoSquare n r c α β hα hβ).row_bijective,
        (genAlgoSquare n r c α β hα hβ).col_bijective⟩ := rfl

/-- Evaluating `genAlgoSquare n r c α β hα hβ` at `(i, j)`. -/
@[simp, grind =] lemma genAlgoSquare_apply (n : ℕ) [NeZero n] (r c α β : ℤ)
    (hα : Nat.Coprime α.natAbs r.natAbs) (hβ : Nat.Coprime β.natAbs c.natAbs) (i j : Fin n) :
    genAlgoSquare n r c α β hα hβ i j = genAlgoEntry n r c α β i j := rfl

end GeneralizedAlgorithm

/-! ### Inner Distance of Generalized Algorithm Squares -/

section InnerDistance

private lemma adjDist_zmodToFin {n : ℕ} [NeZero n] (z₁ z₂ : ZMod n) :
    adjDist (zmodToFin n z₁) (zmodToFin n z₂) = adjDist 0 (zmodToFin n (z₂ - z₁)) := by
  simp only [adjDist_eq_valMinAbs, map_zero, zero_sub, finToZMod_zmodToFin,
    ZMod.natAbs_valMinAbs_neg]
  rw [← ZMod.natAbs_valMinAbs_neg (z₁ - z₂), neg_sub]

private lemma algoLine_succ_sub_same {n : ℕ} [NeZero n] (k δ : ℤ) {i₁ i₂ : Fin n}
    (hstep : i₁.val + 1 = i₂.val) (hlt : i₁.val % genAlgoBandLen n k + 1 < genAlgoBandLen n k) :
    algoLine n k δ i₂ - algoLine n k δ i₁ = (k : ZMod n) := by
  let R := genAlgoBandLen n k
  have hR_pos : 0 < R := genAlgoBandLen_pos (NeZero.pos n) k
  have h1lt : 1 < R := by change i₁.val % R + 1 < R at hlt; omega
  have hdiv : i₂.val / genAlgoBandLen n k = i₁.val / genAlgoBandLen n k := by
    change i₂.val / R = i₁.val / R
    rw [← hstep, Nat.add_div_eq_of_add_mod_lt (by rw [Nat.mod_eq_of_lt h1lt]; exact hlt)]
    simp [Nat.div_eq_of_lt h1lt]
  dsimp only [algoLine]
  rw [hdiv, ← hstep]
  push_cast
  ring

private lemma algoLine_succ_sub_cross {n : ℕ} [NeZero n] (k δ : ℤ) {i₁ i₂ : Fin n}
    (hstep : i₁.val + 1 = i₂.val) (hge : ¬ i₁.val % genAlgoBandLen n k + 1 < genAlgoBandLen n k) :
    algoLine n k δ i₂ - algoLine n k δ i₁ = ((k + δ : ℤ) : ZMod n) := by
  let R := genAlgoBandLen n k
  have hR_pos : 0 < R := genAlgoBandLen_pos (NeZero.pos n) k
  have hmod : i₁.val % R + 1 = R := by
    have := Nat.mod_lt i₁.val hR_pos
    change ¬ i₁.val % R + 1 < R at hge
    omega
  have hdiv : i₂.val / genAlgoBandLen n k = i₁.val / genAlgoBandLen n k + 1 := by
    change i₂.val / R = i₁.val / R + 1
    have hmul : i₂.val = (i₁.val / R + 1) * R := by
      calc i₂.val = i₁.val + 1 := hstep.symm
        _ = R * (i₁.val / R) + i₁.val % R + 1 := by rw [Nat.div_add_mod]
        _ = (i₁.val / R + 1) * R := by rw [add_assoc, hmod]; ring
    rw [hmul, Nat.mul_div_left _ hR_pos]
  dsimp only [algoLine]
  rw [hdiv, ← hstep]
  push_cast
  ring

private lemma algoLine_succ_sub_of_coprime {n : ℕ} [NeZero n] (k δ : ℤ)
    (hk : Nat.gcd n k.natAbs = 1) {i₁ i₂ : Fin n} (hstep : i₁.val + 1 = i₂.val) :
    algoLine n k δ i₂ - algoLine n k δ i₁ = (k : ZMod n) := by
  have hR : genAlgoBandLen n k = n :=
    genAlgoBandLen_eq_self_of_coprime n (Nat.coprime_iff_gcd_eq_one.mpr hk)
  refine algoLine_succ_sub_same k δ hstep ?_
  rw [hR, Nat.mod_eq_of_lt i₁.isLt, hstep]
  exact i₂.isLt

private lemma algoLine_adjDist_ge {n : ℕ} [NeZero n] (hn : 2 ≤ n) (k δ : ℤ) {d : ℕ}
    (hk : d ≤ adjDist 0 (zmodToFin n (k : ZMod n)))
    (hkδ : 1 < Nat.gcd n k.natAbs → d ≤ adjDist 0 (zmodToFin n ((k + δ : ℤ) : ZMod n)))
    {i₁ i₂ : Fin n} (hstep : i₁.val + 1 = i₂.val) :
    d ≤ adjDist 0 (zmodToFin n (algoLine n k δ i₂ - algoLine n k δ i₁)) := by
  have hgpos : 0 < Nat.gcd n k.natAbs := Nat.gcd_pos_of_pos_left _ (by omega)
  by_cases hg : Nat.gcd n k.natAbs = 1
  · rwa [algoLine_succ_sub_of_coprime k δ hg hstep]
  · by_cases hlt : i₁.val % genAlgoBandLen n k + 1 < genAlgoBandLen n k
    · rwa [algoLine_succ_sub_same k δ hstep hlt]
    · rw [algoLine_succ_sub_cross k δ hstep hlt]
      exact hkδ (by omega)

/-- General inner-distance lower bound for `genAlgoSquare`: if `d` bounds `±r (mod n)` and
`±c (mod n)` from below, and also bounds `±(r + α) (mod n)` when `1 < gcd(n, |r|)` and
`±(c + β) (mod n)` when `1 < gcd(n, |c|)`, then `d ≤ (genAlgoSquare n r c α β hα hβ).innerDist`.
-/
theorem le_innerDist_genAlgoSquare {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {r c α β : ℤ} (hα : Nat.Coprime α.natAbs r.natAbs) (hβ : Nat.Coprime β.natAbs c.natAbs)
    {d : ℕ}
    (hr : d ≤ adjDist 0 (zmodToFin n (r : ZMod n)))
    (hc : d ≤ adjDist 0 (zmodToFin n (c : ZMod n)))
    (hrα : 1 < Nat.gcd n r.natAbs → d ≤ adjDist 0 (zmodToFin n ((r + α : ℤ) : ZMod n)))
    (hcβ : 1 < Nat.gcd n c.natAbs → d ≤ adjDist 0 (zmodToFin n ((c + β : ℤ) : ZMod n))) :
    d ≤ innerDist (genAlgoSquare n r c α β hα hβ) := by
  rw [le_innerDist_iff _ hn]
  intro p q hpq
  rcases hpq with ⟨hrow, hcol | hcol⟩ | ⟨hcol, hrow | hrow⟩
  · simp only [genAlgoSquare_apply]
    rw [genAlgoEntry_eq_zmodToFin_add, genAlgoEntry_eq_zmodToFin_add, adjDist_zmodToFin,
      hrow, add_sub_add_left_eq_sub]
    exact algoLine_adjDist_ge hn c β hc hcβ hcol
  · rw [adjDist_comm]
    simp only [genAlgoSquare_apply]
    rw [genAlgoEntry_eq_zmodToFin_add, genAlgoEntry_eq_zmodToFin_add, adjDist_zmodToFin,
      hrow, add_sub_add_left_eq_sub]
    exact algoLine_adjDist_ge hn c β hc hcβ hcol
  · simp only [genAlgoSquare_apply]
    rw [genAlgoEntry_eq_zmodToFin_add, genAlgoEntry_eq_zmodToFin_add, adjDist_zmodToFin,
      hcol, add_sub_add_right_eq_sub]
    exact algoLine_adjDist_ge hn r α hr hrα hrow
  · rw [adjDist_comm]
    simp only [genAlgoSquare_apply]
    rw [genAlgoEntry_eq_zmodToFin_add, genAlgoEntry_eq_zmodToFin_add, adjDist_zmodToFin,
      hcol, add_sub_add_right_eq_sub]
    exact algoLine_adjDist_ge hn r α hr hrα hrow

/-- Exact repaired inner-distance formula for `genAlgoSquare` when `1 ≤ r, c < n`: the
`±(r + α)` term enters iff `1 < gcd(n, |r|)`, and the `±(c + β)` term enters iff
`1 < gcd(n, |c|)`. -/
theorem innerDist_genAlgoSquare_eq {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {r c α β : ℤ} (hr1 : 1 ≤ r) (hrn : r < n) (hc1 : 1 ≤ c) (hcn : c < n)
    {hα : Nat.Coprime α.natAbs r.natAbs} {hβ : Nat.Coprime β.natAbs c.natAbs} :
    innerDist (genAlgoSquare n r c α β hα hβ) =
      min (if 1 < Nat.gcd n r.natAbs then
          min (adjDist 0 (zmodToFin n (r : ZMod n)))
            (adjDist 0 (zmodToFin n ((r + α : ℤ) : ZMod n)))
        else adjDist 0 (zmodToFin n (r : ZMod n)))
        (if 1 < Nat.gcd n c.natAbs then
          min (adjDist 0 (zmodToFin n (c : ZMod n)))
            (adjDist 0 (zmodToFin n ((c + β : ℤ) : ZMod n)))
        else adjDist 0 (zmodToFin n (c : ZMod n))) := by
  let L := genAlgoSquare n r c α β hα hβ
  have hR2 : 2 ≤ genAlgoBandLen n r := two_le_genAlgoBandLen hr1 hrn
  have hC2 : 2 ≤ genAlgoStackLen n c := two_le_genAlgoStackLen hc1 hcn
  have hv_same : innerDist L ≤ adjDist 0 (zmodToFin n (r : ZMod n)) := by
    let p : Fin n × Fin n := (0, 0)
    let q : Fin n × Fin n := (⟨1, by omega⟩, 0)
    have hle := innerDist_le_of_gridAdj L (Or.inr ⟨rfl, Or.inl rfl⟩ : GridAdj p q)
    simp only [L, genAlgoSquare_apply] at hle
    have hlt : p.1.val % genAlgoBandLen n r + 1 < genAlgoBandLen n r := by
      dsimp [p]; omega
    rw [genAlgoEntry_eq_zmodToFin_add, genAlgoEntry_eq_zmodToFin_add, adjDist_zmodToFin,
      add_sub_add_right_eq_sub, algoLine_succ_sub_same r α rfl hlt] at hle
    exact hle
  have hh_same : innerDist L ≤ adjDist 0 (zmodToFin n (c : ZMod n)) := by
    let p : Fin n × Fin n := (0, 0)
    let q : Fin n × Fin n := (0, ⟨1, by omega⟩)
    have hle := innerDist_le_of_gridAdj L (Or.inl ⟨rfl, Or.inl rfl⟩ : GridAdj p q)
    simp only [L, genAlgoSquare_apply] at hle
    have hlt : p.2.val % genAlgoBandLen n c + 1 < genAlgoBandLen n c := by
      dsimp [p]; change 0 % genAlgoStackLen n c + 1 < genAlgoStackLen n c
      rw [Nat.zero_mod]; omega
    rw [genAlgoEntry_eq_zmodToFin_add, genAlgoEntry_eq_zmodToFin_add, adjDist_zmodToFin,
      add_sub_add_left_eq_sub, algoLine_succ_sub_same c β rfl hlt] at hle
    exact hle
  have hv_cross : 1 < Nat.gcd n r.natAbs →
      innerDist L ≤ adjDist 0 (zmodToFin n ((r + α : ℤ) : ZMod n)) := by
    intro hgr
    let R := genAlgoBandLen n r
    have hRn : R < n := by
      calc R < R * 2 := lt_mul_of_one_lt_right (genAlgoBandLen_pos (by omega) r) one_lt_two
        _ ≤ R * Nat.gcd n r.natAbs := Nat.mul_le_mul_left R hgr
        _ = n := genAlgoBandLen_mul_gcd n r
    let p : Fin n × Fin n := (⟨R - 1, by omega⟩, 0)
    let q : Fin n × Fin n := (⟨R, hRn⟩, 0)
    have hstep : p.1.val + 1 = q.1.val := by dsimp [p, q]; omega
    have hle := innerDist_le_of_gridAdj L (Or.inr ⟨rfl, Or.inl hstep⟩ : GridAdj p q)
    have hge : ¬ p.1.val % R + 1 < R := by
      dsimp [p]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp only [L, genAlgoSquare_apply] at hle
    rw [genAlgoEntry_eq_zmodToFin_add, genAlgoEntry_eq_zmodToFin_add, adjDist_zmodToFin,
      add_sub_add_right_eq_sub, algoLine_succ_sub_cross r α hstep hge] at hle
    exact hle
  have hh_cross : 1 < Nat.gcd n c.natAbs →
      innerDist L ≤ adjDist 0 (zmodToFin n ((c + β : ℤ) : ZMod n)) := by
    intro hgc
    let C := genAlgoStackLen n c
    have hCn : C < n := by
      calc C < C * 2 := lt_mul_of_one_lt_right (genAlgoStackLen_pos (by omega) c) one_lt_two
        _ ≤ C * Nat.gcd n c.natAbs := Nat.mul_le_mul_left C hgc
        _ = n := genAlgoStackLen_mul_gcd n c
    let p : Fin n × Fin n := (0, ⟨C - 1, by omega⟩)
    let q : Fin n × Fin n := (0, ⟨C, hCn⟩)
    have hstep : p.2.val + 1 = q.2.val := by dsimp [p, q]; omega
    have hle := innerDist_le_of_gridAdj L (Or.inl ⟨rfl, Or.inl hstep⟩ : GridAdj p q)
    have hge : ¬ p.2.val % genAlgoBandLen n c + 1 < genAlgoBandLen n c := by
      change ¬ (C - 1) % C + 1 < C; rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp only [L, genAlgoSquare_apply] at hle
    rw [genAlgoEntry_eq_zmodToFin_add, genAlgoEntry_eq_zmodToFin_add, adjDist_zmodToFin,
      add_sub_add_left_eq_sub, algoLine_succ_sub_cross c β hstep hge] at hle
    exact hle
  apply le_antisymm
  · refine le_min ?_ ?_ <;> split_ifs with hg
    · exact le_min hv_same (hv_cross hg)
    · exact hv_same
    · exact le_min hh_same (hh_cross hg)
    · exact hh_same
  · refine le_innerDist_genAlgoSquare hn hα hβ ?_ ?_ ?_ ?_
    · refine min_le_of_left_le ?_; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
    · refine min_le_of_right_le ?_; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
    · intro hgr; refine min_le_of_left_le ?_; split_ifs; exact min_le_right _ _
    · intro hgc; refine min_le_of_right_le ?_; split_ifs; exact min_le_right _ _

/-- Counterexample (`n = 3, r = 1, c = 1, α = -1, β = -1`) refuting the unguarded 4-term
minimum formula: the generalized algorithm yields inner distance `1`, whereas the naive 4-term
minimum equals `0`. -/
theorem not_innerDist_genAlgoSquare_naive_fin3 :
    innerDist (genAlgoSquare 3 1 1 (-1) (-1) (by decide) (by decide)) ≠
      min (min (adjDist 0 (zmodToFin 3 (1 : ZMod 3)))
          (adjDist 0 (zmodToFin 3 (1 : ZMod 3))))
        (min (adjDist 0 (zmodToFin 3 ((1 + (-1) : ℤ) : ZMod 3)))
          (adjDist 0 (zmodToFin 3 ((1 + (-1) : ℤ) : ZMod 3)))) := by
  have hid : innerDist (genAlgoSquare 3 1 1 (-1) (-1) (by decide) (by decide)) = 1 := by
    rw [innerDist_genAlgoSquare_eq (by omega) (by omega) (by omega) (by omega) (by omega)]
    decide
  have hnaive :
      min (min (adjDist 0 (zmodToFin 3 (1 : ZMod 3)))
          (adjDist 0 (zmodToFin 3 (1 : ZMod 3))))
        (min (adjDist 0 (zmodToFin 3 ((1 + (-1) : ℤ) : ZMod 3)))
          (adjDist 0 (zmodToFin 3 ((1 + (-1) : ℤ) : ZMod 3)))) = 0 := by decide
  omega

/-- Non-degenerate counterexample (`n = 5, r = 2, c = 2, α = -1, β = -1`) refuting the unguarded
4-term minimum formula: all conditions of the generalized algorithm hold and the true inner
distance is `2`, whereas the naive 4-term minimum equals `1`. -/
theorem not_innerDist_genAlgoSquare_naive_fin5 :
    innerDist (genAlgoSquare 5 2 2 (-1) (-1) (by decide) (by decide)) ≠
      min (min (adjDist 0 (zmodToFin 5 (2 : ZMod 5)))
          (adjDist 0 (zmodToFin 5 (2 : ZMod 5))))
        (min (adjDist 0 (zmodToFin 5 ((2 + (-1) : ℤ) : ZMod 5)))
          (adjDist 0 (zmodToFin 5 ((2 + (-1) : ℤ) : ZMod 5)))) := by
  have hid : innerDist (genAlgoSquare 5 2 2 (-1) (-1) (by decide) (by decide)) = 2 := by
    rw [innerDist_genAlgoSquare_eq (by omega) (by omega) (by omega) (by omega) (by omega)]
    decide
  have hnaive :
      min (min (adjDist 0 (zmodToFin 5 (2 : ZMod 5)))
          (adjDist 0 (zmodToFin 5 (2 : ZMod 5))))
        (min (adjDist 0 (zmodToFin 5 ((2 + (-1) : ℤ) : ZMod 5)))
          (adjDist 0 (zmodToFin 5 ((2 + (-1) : ℤ) : ZMod 5)))) = 1 := by decide
  omega

end InnerDistance

/-! ### Isotopy to Circulant Squares -/

section Isotopy

/-- Every Latin square generated by the generalized algorithm is isotopic to the canonical
circulant Latin square `circulantSquare n`. -/
theorem genAlgoSquare_isotopic_circulant (n : ℕ) [NeZero n] (r c α β : ℤ)
    (hα : Nat.Coprime α.natAbs r.natAbs) (hβ : Nat.Coprime β.natAbs c.natAbs) :
    (genAlgoSquare n r c α β hα hβ).Isotopic (circulantSquare n) := by
  let L := genAlgoSquare n r c α β hα hβ
  have hadd : ∀ i j : Fin n, L i j = L i 0 + L 0 j := fun i j ↦ by
    apply (finToZMod n).injective
    simp only [L, genAlgoSquare_apply, genAlgoEntry_eq_zmodToFin_add, map_add,
      finToZMod_zmodToFin]
    have h0r : algoLine n r α 0 = 0 := by simp [algoLine]
    have h0c : algoLine n c β 0 = 0 := by simp [algoLine]
    rw [h0r, h0c, add_zero, zero_add]
  refine ⟨⟨(L.colEquiv 0).trans ⟨Neg.neg, Neg.neg, neg_neg, neg_neg⟩,
    L.rowEquiv 0, Equiv.refl (Fin n), fun i j ↦ ?_⟩⟩
  simp only [Equiv.refl_apply, circulantSquare_apply, Equiv.trans_apply, L.colEquiv_apply,
    L.rowEquiv_apply, Equiv.coe_fn_mk, sub_neg_eq_add]
  rw [add_comm, hadd i j]

end Isotopy

/-! ### Section 2.3 Concrete `6 × 6`, `9 × 9`, and `10 × 10` Witnesses -/

section Witnesses

/-- Figure 3: non-circulant `6 × 6` generalized-algorithm Latin square with parameters
`r = 4, c = 2, α = -1, β = 1` (`R = 3, C = 3`). -/
def fig3Square : LatinSquare (Fin 6) := genAlgoSquare 6 4 2 (-1) 1 (by decide) (by decide)

/-- Definitional unfolding of `LatinSquare.fig3Square`. -/
lemma fig3Square_def :
    fig3Square = genAlgoSquare 6 4 2 (-1) 1 (by decide) (by decide) := rfl

/-- Evaluating `fig3Square` at `(i, j)`. -/
@[simp, grind =] lemma fig3Square_apply (i j : Fin 6) :
    fig3Square i j = genAlgoEntry 6 4 2 (-1) 1 i j := rfl

/-- `fig3Square` has inner distance `2`. -/
theorem fig3Square_innerDist_eq_two : innerDist fig3Square = 2 := by
  rw [fig3Square_def,
    innerDist_genAlgoSquare_eq (by omega) (by omega) (by omega) (by omega) (by omega)]
  decide

/-- `fig3Square` is not circulant. -/
theorem not_isCirculant_fig3Square : ¬ IsCirculant fig3Square := by
  intro h
  rw [isCirculant_iff] at h
  have h02 := congrArg (finToZMod 6) (h 0 2)
  simp only [fig3Square_apply, genAlgoEntry_apply, finToZMod_zmodToFin] at h02
  revert h02
  decide

/-- Figure 4: `9 × 9` generalized-algorithm Latin square with parameters
`r = 5, c = 4, α = 9, β = 9` (`R = 9, C = 9`). -/
def fig4Square : LatinSquare (Fin 9) := genAlgoSquare 9 5 4 9 9 (by decide) (by decide)

/-- Definitional unfolding of `LatinSquare.fig4Square`. -/
lemma fig4Square_def :
    fig4Square = genAlgoSquare 9 5 4 9 9 (by decide) (by decide) := rfl

/-- Evaluating `fig4Square` at `(i, j)`. -/
@[simp, grind =] lemma fig4Square_apply (i j : Fin 9) :
    fig4Square i j = genAlgoEntry 9 5 4 9 9 i j := rfl

/-- `fig4Square` has inner distance `4`. -/
theorem fig4Square_innerDist_eq_four : innerDist fig4Square = 4 := by
  rw [fig4Square_def,
    innerDist_genAlgoSquare_eq (by omega) (by omega) (by omega) (by omega) (by omega)]
  decide

/-- Figure 5: `10 × 10` generalized-algorithm Latin square with parameters
`r = 5, c = 4, α = 1, β = 1` (`R = 2, C = 5`). -/
def fig5Square : LatinSquare (Fin 10) := genAlgoSquare 10 5 4 1 1 (by decide) (by decide)

/-- Definitional unfolding of `LatinSquare.fig5Square`. -/
lemma fig5Square_def :
    fig5Square = genAlgoSquare 10 5 4 1 1 (by decide) (by decide) := rfl

/-- Evaluating `fig5Square` at `(i, j)`. -/
@[simp, grind =] lemma fig5Square_apply (i j : Fin 10) :
    fig5Square i j = genAlgoEntry 10 5 4 1 1 i j := rfl

/-- `fig5Square` has inner distance `4`. -/
theorem fig5Square_innerDist_eq_four : innerDist fig5Square = 4 := by
  rw [fig5Square_def,
    innerDist_genAlgoSquare_eq (by omega) (by omega) (by omega) (by omega) (by omega)]
  decide

end Witnesses

end Papers.arxiv_2107_06437
