module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaik Basheeruddin Shah, Vijay Kumar
   Chakka, Arikatla Satyanarayana Reddy, "Orthogonal and Non-Orthogonal Signal Representations
   Using New Transformation Matrices Having NPM Structure", arXiv:2107.06173 (v1),
   https://arxiv.org/abs/2107.06173, DOI: https://doi.org/10.1109/TSP.2020.2971936. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_06173.Defs
public import Papers.arxiv_2107_06173.PeriodDictionaries
import Papers.arxiv_2107_06173.ConjugatePairSums
import Papers.arxiv_2107_06173.NestedPeriodicDFT

/-!
# Basis Equivalence and Full Row Rank of Period-Set Dictionaries

Proves $N$-independent invertible right-multiplication equivalences
$\mathbf{D}_{N,S} = \mathbf{F}_{N,S} \mathbf{U}_S$ relating the RPT, OCCPT, CCPT$^{(1)}$, and
CCPT$^{(2)}$ period-set dictionaries to the Farey dictionary `fareyPeriodDict N S`, and deduces
full row rank $N$, adjoint injectivity, and surjectivity whenever $N \le \hat{N}$.

## Main declarations

* `Papers.arxiv_2107_06173.exists_isUnit_rptGenBlock_eq`,
  `exists_isUnit_occptGenBlock_eq`, `exists_isUnit_ccpt1GenBlock_eq`,
  `exists_isUnit_ccpt2GenBlock_eq`: $N$-independent invertible block change of basis for each
  period $p \ge 1$.
* `Papers.arxiv_2107_06173.blockDiagPeriodMatrix`: block-diagonal assembly of $\varphi(p) \times
  \varphi(p)$ matrices over $S$.
* `Papers.arxiv_2107_06173.exists_isUnit_rptPeriodDict_eq`,
  `exists_isUnit_ccpt1PeriodDict_eq`, `exists_isUnit_ccpt2PeriodDict_eq`,
  `exists_isUnit_occptPeriodDict_eq`: global $N$-independent invertible change-of-basis matrices.
* `Papers.arxiv_2107_06173.rank_rptPeriodDict`, `rank_ccpt1PeriodDict`,
  `rank_ccpt2PeriodDict`, `rank_occptPeriodDict` (and adjoint-injectivity / surjectivity
  counterparts): full row rank $N$ for all five dictionaries when $N \le \hat{N}$.

## Source correspondence

* `bare_jrnl.tex` (`arXiv:2107.06173v1`): Section VIII-B
  (lines 1936–1964).
-/

public section

namespace Papers.arxiv_2107_06173

open scoped BigOperators Matrix ComplexConjugate

private lemma injective_stdAddChar_local (p : ℕ) [NeZero p] :
    Function.Injective (ZMod.stdAddChar : ZMod p → ℂ) := fun _ _ h ↦
  ZMod.injective_toCircle (Subtype.ext (by simpa only [ZMod.stdAddChar_apply] using h))

private lemma sum_totient_coprimeOrderEmb_local {p : ℕ} (hp : 1 ≤ p) {α : Type*}
    [AddCommMonoid α] (g : ℕ → α) :
    (∑ j : Fin p.totient, g (coprimeOrderEmb p hp j)) = ∑ m ∈ coprimeSet p, g m :=
  Finset.sum_bij (fun j _ ↦ coprimeOrderEmb p hp j) (fun j _ ↦ coprimeOrderEmb_mem hp j)
    (fun _ _ _ _ h ↦ (coprimeOrderEmb p hp).injective h)
    (fun m hm ↦ by
      have hr : m ∈ Set.range (coprimeOrderEmb p hp) := by
        rw [coprimeOrderEmb_def, Finset.range_orderEmbOfFin]; exact hm
      rcases hr with ⟨j, rfl⟩; exact ⟨j, Finset.mem_univ j, rfl⟩)
    (fun _ _ ↦ rfl)

private noncomputable def rptBlockChange {p : ℕ} (hp : 1 ≤ p) :
    Matrix (Fin p.totient) (Fin p.totient) ℂ :=
  have : NeZero p := ⟨by omega⟩
  Matrix.vandermonde fun r ↦ ZMod.stdAddChar (-(coprimeOrderEmb p hp r : ZMod p))

private lemma isUnit_rptBlockChange {p : ℕ} (hp : 1 ≤ p) : IsUnit (rptBlockChange hp) := by
  have : NeZero p := ⟨by omega⟩
  refine (Matrix.isUnit_iff_isUnit_det _).mpr
    ((Matrix.det_vandermonde_ne_zero_iff.mpr ?_).isUnit)
  intro r₁ r₂ heq
  have hcast : (coprimeOrderEmb p hp r₁ : ZMod p) = (coprimeOrderEmb p hp r₂ : ZMod p) :=
    neg_inj.mp (injective_stdAddChar_local p heq)
  rcases eq_or_lt_of_le hp with rfl | hp2
  · exact Fin.ext (by have : Nat.totient 1 = 1 := rfl; omega)
  · have hlt : ∀ r, coprimeOrderEmb p hp r < p := fun r ↦ by
      have hm := mem_coprimeSet_iff.mp (coprimeOrderEmb_mem hp r)
      exact lt_of_le_of_ne hm.1.2 (fun h ↦ by rw [h, Nat.coprime_self] at hm; omega)
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt (hlt r₁), ZMod.val_natCast_of_lt (hlt r₂)] at hval
    exact (coprimeOrderEmb p hp).injective hval

/-- For $1 \le p$, `rptGenBlock N p = fareyGenBlock N p * U` for an invertible matrix `U`
independent of `N`. -/
theorem exists_isUnit_rptGenBlock_eq {p : ℕ} (hp : 1 ≤ p) :
    ∃ U : Matrix (Fin p.totient) (Fin p.totient) ℂ,
      IsUnit U ∧ ∀ N : ℕ, rptGenBlock N p = fareyGenBlock N p * U := by
  have : NeZero p := ⟨by omega⟩
  refine ⟨rptBlockChange hp, isUnit_rptBlockChange hp, fun N ↦ ?_⟩
  ext n j
  rw [rptGenBlock_apply, dite_eq_left hp, Matrix.mul_apply,
    ← sum_coprimeSet_dftAtom_eq_ramanujanSeq p ((n : ℤ) - j),
    ← sum_totient_coprimeOrderEmb_local hp (fun m ↦ dftAtom p (m : ℤ) ((n : ℤ) - j))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [fareyGenBlock_apply, dite_eq_left hp, rptBlockChange, Matrix.vandermonde_apply,
    dftAtom_eq_stdAddChar, dftAtom_eq_stdAddChar, ← AddChar.map_nsmul_eq_pow,
    ← AddChar.map_add_eq_mul]
  congr 1; simp only [Int.cast_sub, Int.cast_natCast, nsmul_eq_mul]; ring

private noncomputable def halfIdx1 (p : ℕ) (hp3 : 3 ≤ p) (m : Fin (p.totient / 2)) :
    Fin p.totient :=
  let k := halfCoprimeOrderEmb p hp3 m
  have hk : k ∈ Set.range (coprimeOrderEmb p (by omega)) := by
    rw [coprimeOrderEmb_def, Finset.range_orderEmbOfFin]
    rcases mem_strictCoprimeHalfSet_iff.mp (halfCoprimeOrderEmb_mem hp3 m) with ⟨_, ⟨hk1, hk2⟩, hc⟩
    exact mem_coprimeSet_iff.mpr ⟨⟨hk1, le_trans hk2 (Nat.div_le_self p 2)⟩, hc⟩
  Classical.choose hk

private lemma coprimeOrderEmb_halfIdx1 {p : ℕ} (hp3 : 3 ≤ p) (m : Fin (p.totient / 2)) :
    coprimeOrderEmb p (by omega) (halfIdx1 p hp3 m) = halfCoprimeOrderEmb p hp3 m := by
  classical
  exact Classical.choose_spec
    (show halfCoprimeOrderEmb p hp3 m ∈ Set.range (coprimeOrderEmb p (by omega)) by
      rw [coprimeOrderEmb_def, Finset.range_orderEmbOfFin]
      rcases mem_strictCoprimeHalfSet_iff.mp (halfCoprimeOrderEmb_mem hp3 m) with
        ⟨_, ⟨hk1, hk2⟩, hc⟩
      exact mem_coprimeSet_iff.mpr ⟨⟨hk1, le_trans hk2 (Nat.div_le_self p 2)⟩, hc⟩)

private lemma halfCoprime_bounds {p : ℕ} (hp3 : 3 ≤ p) (m : Fin (p.totient / 2)) :
    1 ≤ halfCoprimeOrderEmb p hp3 m ∧ 2 * halfCoprimeOrderEmb p hp3 m < p := by
  rcases mem_strictCoprimeHalfSet_iff.mp (halfCoprimeOrderEmb_mem hp3 m) with ⟨_, ⟨hk1, hk2⟩, hc⟩
  refine ⟨hk1, lt_of_le_of_ne (by omega) fun heq ↦ ?_⟩
  have := Nat.eq_one_of_dvd_coprimes hc dvd_rfl ⟨2, by omega⟩
  omega

private noncomputable def halfIdx2 (p : ℕ) (hp3 : 3 ≤ p) (m : Fin (p.totient / 2)) :
    Fin p.totient :=
  let k := halfCoprimeOrderEmb p hp3 m
  have hk : p - k ∈ Set.range (coprimeOrderEmb p (by omega)) := by
    rw [coprimeOrderEmb_def, Finset.range_orderEmbOfFin]
    rcases mem_strictCoprimeHalfSet_iff.mp (halfCoprimeOrderEmb_mem hp3 m) with ⟨_, ⟨hk1, hk2⟩, hc⟩
    have hlt := (halfCoprime_bounds hp3 m).2
    exact mem_coprimeSet_iff.mpr
      ⟨⟨by omega, by omega⟩, (Nat.coprime_self_sub_left (by omega)).mpr hc⟩
  Classical.choose hk

private lemma coprimeOrderEmb_halfIdx2 {p : ℕ} (hp3 : 3 ≤ p) (m : Fin (p.totient / 2)) :
    coprimeOrderEmb p (by omega) (halfIdx2 p hp3 m) = p - halfCoprimeOrderEmb p hp3 m := by
  classical
  exact Classical.choose_spec
    (show p - halfCoprimeOrderEmb p hp3 m ∈ Set.range (coprimeOrderEmb p (by omega)) by
      rw [coprimeOrderEmb_def, Finset.range_orderEmbOfFin]
      rcases mem_strictCoprimeHalfSet_iff.mp (halfCoprimeOrderEmb_mem hp3 m) with
        ⟨_, ⟨hk1, hk2⟩, hc⟩
      have hlt := (halfCoprime_bounds hp3 m).2
      exact mem_coprimeSet_iff.mpr
        ⟨⟨by omega, by omega⟩, (Nat.coprime_self_sub_left (by omega)).mpr hc⟩)

private noncomputable def halfPairEquiv (p : ℕ) (hp3 : 3 ≤ p) :
    Fin (p.totient / 2) × Bool ≃ Fin p.totient :=
  Equiv.ofBijective (fun mb ↦ if mb.2 then halfIdx2 p hp3 mb.1 else halfIdx1 p hp3 mb.1) (by
    have hinj : Function.Injective
        (fun mb : Fin (p.totient / 2) × Bool ↦
          if mb.2 then halfIdx2 p hp3 mb.1 else halfIdx1 p hp3 mb.1) := by
      rintro ⟨m₁, b₁⟩ ⟨m₂, b₂⟩ heq
      change (if b₁ then halfIdx2 p hp3 m₁ else halfIdx1 p hp3 m₁) =
        (if b₂ then halfIdx2 p hp3 m₂ else halfIdx1 p hp3 m₂) at heq
      have hb1 := halfCoprime_bounds hp3 m₁
      have hb2 := halfCoprime_bounds hp3 m₂
      cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at heq
      · have hcop := congrArg (coprimeOrderEmb p (by omega)) heq
        rw [coprimeOrderEmb_halfIdx1, coprimeOrderEmb_halfIdx1] at hcop
        exact Prod.ext ((halfCoprimeOrderEmb p hp3).injective hcop) rfl
      · have hcop := congrArg (coprimeOrderEmb p (by omega)) heq
        rw [coprimeOrderEmb_halfIdx1, coprimeOrderEmb_halfIdx2] at hcop
        exfalso; omega
      · have hcop := congrArg (coprimeOrderEmb p (by omega)) heq
        rw [coprimeOrderEmb_halfIdx2, coprimeOrderEmb_halfIdx1] at hcop
        exfalso; omega
      · have hcop := congrArg (coprimeOrderEmb p (by omega)) heq
        rw [coprimeOrderEmb_halfIdx2, coprimeOrderEmb_halfIdx2] at hcop
        have hkm : halfCoprimeOrderEmb p hp3 m₁ = halfCoprimeOrderEmb p hp3 m₂ := by omega
        exact Prod.ext ((halfCoprimeOrderEmb p hp3).injective hkm) rfl
    have hcard : Fintype.card (Fin (p.totient / 2) × Bool) = Fintype.card (Fin p.totient) := by
      have hev := two_mul_card_strictCoprimeHalfSet hp3
      rw [card_strictCoprimeHalfSet hp3] at hev
      simp [Fintype.card_prod, Fintype.card_bool, mul_comm, hev]
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩)

private lemma halfPairEquiv_apply (p : ℕ) (hp3 : 3 ≤ p) (m : Fin (p.totient / 2)) (b : Bool) :
    halfPairEquiv p hp3 (m, b) = if b then halfIdx2 p hp3 m else halfIdx1 p hp3 m := rfl

private def evenOddEquiv (p : ℕ) (hp3 : 3 ≤ p) :
    Fin (p.totient / 2) × Bool ≃ Fin p.totient where
  toFun mb := ⟨2 * mb.1.1 + cond mb.2 1 0, by
    have hev := two_mul_card_strictCoprimeHalfSet hp3
    rw [card_strictCoprimeHalfSet hp3] at hev
    cases mb.2 <;> simp <;> omega⟩
  invFun j := ⟨⟨j.1 / 2, by
    have hev := two_mul_card_strictCoprimeHalfSet hp3
    rw [card_strictCoprimeHalfSet hp3] at hev
    omega⟩, decide (j.1 % 2 = 1)⟩
  left_inv mb := by
    rcases mb with ⟨m, b⟩
    cases b
    · refine Prod.ext (Fin.ext (by simp)) ?_
      change decide ((2 * m.1 + 0) % 2 = 1) = false
      rw [decide_eq_false_iff_not]; omega
    · refine Prod.ext (Fin.ext (by simp; omega)) ?_
      change decide ((2 * m.1 + 1) % 2 = 1) = true
      rw [decide_eq_true_iff]; omega
  right_inv j := by
    ext; dsimp only
    by_cases h : j.1 % 2 = 1 <;> simp [h] <;> omega

private def twoByTwo (a b c d : ℂ) : Matrix Bool Bool ℂ :=
  Matrix.of fun r s ↦ match r, s with
    | false, false => a
    | false, true => b
    | true, false => c
    | true, true => d

private lemma twoByTwo_ff (a b c d : ℂ) : twoByTwo a b c d false false = a := rfl
private lemma twoByTwo_ft (a b c d : ℂ) : twoByTwo a b c d false true = b := rfl
private lemma twoByTwo_tf (a b c d : ℂ) : twoByTwo a b c d true false = c := rfl
private lemma twoByTwo_tt (a b c d : ℂ) : twoByTwo a b c d true true = d := rfl

private lemma isUnit_twoByTwo {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) :
    IsUnit (twoByTwo a b c d) := by
  let Δ := a * d - b * c
  have hΔ : Δ ≠ 0 := hdet
  let invM := twoByTwo (d / Δ) (-b / Δ) (-c / Δ) (a / Δ)
  refine ⟨⟨twoByTwo a b c d, invM, ?_, ?_⟩, rfl⟩
  · ext r s; cases r <;> cases s
    · simp [twoByTwo, invM, Matrix.mul_apply]; field_simp [hΔ]; dsimp only [Δ]; ring
    · simp [twoByTwo, invM, Matrix.mul_apply]; ring
    · simp [twoByTwo, invM, Matrix.mul_apply]; ring
    · simp [twoByTwo, invM, Matrix.mul_apply]; field_simp [hΔ]; dsimp only [Δ]; ring
  · ext r s; cases r <;> cases s
    · simp [twoByTwo, invM, Matrix.mul_apply]; field_simp [hΔ]; dsimp only [Δ]; ring
    · simp [twoByTwo, invM, Matrix.mul_apply]; ring
    · simp [twoByTwo, invM, Matrix.mul_apply]; ring
    · simp [twoByTwo, invM, Matrix.mul_apply]; field_simp [hΔ]; dsimp only [Δ]; ring

private def blockDiag2x2 {M : ℕ} (B : Fin M → Matrix Bool Bool ℂ) :
    Matrix (Fin M × Bool) (Fin M × Bool) ℂ :=
  Matrix.of fun p₁ p₂ ↦ if p₁.1 = p₂.1 then B p₁.1 p₁.2 p₂.2 else 0

private lemma blockDiag2x2_mul {M : ℕ} (A B : Fin M → Matrix Bool Bool ℂ) :
    blockDiag2x2 A * blockDiag2x2 B = blockDiag2x2 (fun m ↦ A m * B m) := by
  ext ⟨m₁, b₁⟩ ⟨m₂, b₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [blockDiag2x2, Matrix.of_apply]
  rw [Finset.sum_eq_single m₁ (fun m _ hm ↦ by simp [hm.symm])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  by_cases hm : m₁ = m₂
  · subst hm; simp [Matrix.mul_apply]
  · simp [hm]

private lemma isUnit_blockDiag2x2 {M : ℕ} (B : Fin M → Matrix Bool Bool ℂ)
    (hB : ∀ m, IsUnit (B m)) : IsUnit (blockDiag2x2 B) := by
  let Binv : Fin M → Matrix Bool Bool ℂ := fun m ↦ (B m)⁻¹
  have h1 : blockDiag2x2 B * blockDiag2x2 Binv = 1 := by
    rw [blockDiag2x2_mul]
    ext ⟨m₁, b₁⟩ ⟨m₂, b₂⟩
    simp only [blockDiag2x2, Matrix.of_apply, Matrix.one_apply, Prod.ext_iff]
    by_cases hm : m₁ = m₂
    · subst hm
      have hdet : IsUnit (B m₁).det := (Matrix.isUnit_iff_isUnit_det _).mp (hB m₁)
      have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv (B m₁) hdet) b₁) b₂
      simpa [Binv, Matrix.one_apply] using hmul
    · simp [hm]
  have h2 : blockDiag2x2 Binv * blockDiag2x2 B = 1 := by
    rw [blockDiag2x2_mul]
    ext ⟨m₁, b₁⟩ ⟨m₂, b₂⟩
    simp only [blockDiag2x2, Matrix.of_apply, Matrix.one_apply, Prod.ext_iff]
    by_cases hm : m₁ = m₂
    · subst hm
      have hdet : IsUnit (B m₁).det := (Matrix.isUnit_iff_isUnit_det _).mp (hB m₁)
      have hmul := congrFun (congrFun (Matrix.nonsing_inv_mul (B m₁) hdet) b₁) b₂
      simpa [Binv, Matrix.one_apply] using hmul
    · simp [hm]
  exact ⟨⟨blockDiag2x2 B, blockDiag2x2 Binv, h1, h2⟩, rfl⟩

private lemma isUnit_reindex {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e₁ e₂ : α ≃ β) (M : Matrix α α ℂ) (hM : IsUnit M) :
    IsUnit (Matrix.reindex e₁ e₂ M) := by
  obtain ⟨u, hu⟩ := hM
  refine ⟨⟨Matrix.reindex e₁ e₂ M, Matrix.reindex e₂ e₁ (↑u⁻¹ : Matrix α α ℂ), ?_, ?_⟩, rfl⟩
  · ext x y
    rw [Matrix.mul_apply, ← e₂.sum_comp]
    simp [Matrix.reindex_apply, ← Matrix.mul_apply, ← hu, Matrix.one_apply]
  · ext x y
    rw [Matrix.mul_apply, ← e₁.sum_comp]
    simp [Matrix.reindex_apply, ← Matrix.mul_apply, ← hu, Matrix.one_apply]

private lemma fareyGenBlock_mul_blockDiag2x2 {N p : ℕ} (hp3 : 3 ≤ p)
    (B : Fin (p.totient / 2) → Matrix Bool Bool ℂ) (n : Fin N) (j : Fin p.totient) :
    (fareyGenBlock N p * Matrix.reindex (halfPairEquiv p hp3) (evenOddEquiv p hp3)
      (blockDiag2x2 B)) n j =
      let m := ((evenOddEquiv p hp3).symm j).1
      let b := ((evenOddEquiv p hp3).symm j).2
      let k := halfCoprimeOrderEmb p hp3 m
      dftAtom p (k : ℤ) (n : ℤ) * B m false b +
        dftAtom p ((p : ℤ) - (k : ℤ)) (n : ℤ) * B m true b := by
  dsimp only
  set m := ((evenOddEquiv p hp3).symm j).1
  set b := ((evenOddEquiv p hp3).symm j).2
  rw [Matrix.mul_apply, ← (halfPairEquiv p hp3).sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ m' : Fin (p.totient / 2),
      (∑ b' : Bool, fareyGenBlock N p n (halfPairEquiv p hp3 (m', b')) *
        Matrix.reindex (halfPairEquiv p hp3) (evenOddEquiv p hp3) (blockDiag2x2 B)
          (halfPairEquiv p hp3 (m', b')) j) =
      if m' = m then
        ∑ b' : Bool, fareyGenBlock N p n (halfPairEquiv p hp3 (m, b')) * B m b' b
      else 0 := fun m' ↦ by
    split_ifs with hm
    · subst hm
      refine Finset.sum_congr rfl fun b' _ ↦ ?_
      simp [Matrix.reindex_apply, blockDiag2x2, m, b]
    · simp [Matrix.reindex_apply, blockDiag2x2, m, hm]
  rw [Finset.sum_congr rfl fun m' _ ↦ hterm m', Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ _), Fintype.sum_bool, add_comm]
  congr 1
  · simp [halfPairEquiv_apply, coprimeOrderEmb_halfIdx1, show 1 ≤ p by omega]
  · have hlt := (halfCoprime_bounds hp3 m).2
    simp [halfPairEquiv_apply, coprimeOrderEmb_halfIdx2, show 1 ≤ p by omega,
      Nat.cast_sub (by omega : halfCoprimeOrderEmb p hp3 m ≤ p)]

private lemma dftAtom_two_one (n : ℤ) : dftAtom 2 1 n = (((-1 : ℝ) ^ n : ℝ) : ℂ) := by
  rw [dftAtom_def, show 2 * ↑Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (n : ℂ) / ((2 : ℕ) : ℂ) =
      (n : ℂ) * (↑Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [Complex.ofReal_zpow, Complex.ofReal_neg, Complex.ofReal_one]

private lemma fareyGenBlock_le_two (N p : ℕ) (hp : 1 ≤ p) (hp2 : p ≤ 2) (n : Fin N)
    (j : Fin p.totient) :
    fareyGenBlock N p n j = (ccps1 p 1 (n : ℤ) : ℂ) := by
  rw [fareyGenBlock_apply, dite_eq_left hp]
  have hp_eq : p = 1 ∨ p = 2 := by omega
  rcases hp_eq with rfl | rfl
  · have h0 : coprimeOrderEmb 1 hp j = 1 := by
      have hm := mem_coprimeSet_iff.mp (coprimeOrderEmb_mem hp j); omega
    rw [h0, ccps1_one, dftAtom_def]
    simp only [Nat.cast_one, Int.cast_one, div_one]
    rw [show 2 * ↑Real.pi * Complex.I * 1 * ((n : ℤ) : ℂ) =
        ((n : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I]
    norm_num
  · have h0 : coprimeOrderEmb 2 hp j = 1 := by
      have hm := mem_coprimeSet_iff.mp (coprimeOrderEmb_mem hp j)
      have hne : coprimeOrderEmb 2 hp j ≠ 2 := by
        intro h; rw [h, Nat.coprime_self] at hm; omega
      omega
    rw [h0, ccps1_two_one]; exact dftAtom_two_one (n : ℤ)

private lemma zeta_sub_inv_ne_zero {p : ℕ} (hp3 : 3 ≤ p) (m : Fin (p.totient / 2)) :
    let ζ := dftAtom p (halfCoprimeOrderEmb p hp3 m : ℤ) 1
    ζ - ζ⁻¹ ≠ 0 := by
  intro ζ heq
  set k := halfCoprimeOrderEmb p hp3 m
  have hb := halfCoprime_bounds hp3 m
  have hζ_def : ζ = Complex.exp (2 * ↑Real.pi * Complex.I * ((k : ℤ) : ℂ) *
      ((1 : ℤ) : ℂ) / ((p : ℕ) : ℂ)) := dftAtom_def p (k : ℤ) 1
  have hζ_ne : ζ ≠ 0 := hζ_def ▸ Complex.exp_ne_zero _
  have hsq : ζ ^ 2 = 1 := by
    have h1 : ζ = ζ⁻¹ := sub_eq_zero.mp heq
    calc ζ ^ 2 = ζ * ζ := sq ζ
      _ = ζ * ζ⁻¹ := by conv_rhs => rw [← h1]
      _ = 1 := mul_inv_cancel₀ hζ_ne
  have hexp : Complex.exp (2 * ↑Real.pi * Complex.I * (2 * (k : ℂ)) / (p : ℂ)) = 1 := by
    rw [show 2 * ↑Real.pi * Complex.I * (2 * (k : ℂ)) / (p : ℂ) =
        ((2 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I * ((k : ℤ) : ℂ) * ((1 : ℤ) : ℂ) /
          ((p : ℕ) : ℂ)) by push_cast; ring,
      Complex.exp_nat_mul, ← hζ_def]
    exact hsq
  rcases Complex.exp_eq_one_iff.mp hexp with ⟨q, hq⟩
  have h2piI : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq' := congr_arg (· * (p : ℂ)) hq
  rw [div_mul_cancel₀ _ hpC] at hq'
  have hC : (2 * (k : ℂ)) = (q : ℂ) * (p : ℂ) :=
    mul_left_cancel₀ h2piI (by linear_combination hq')
  have hZ : 2 * (k : ℤ) = q * (p : ℤ) := by exact_mod_cast hC
  have hk_pos : (0 : ℤ) < 2 * (k : ℤ) := by omega
  have hkp : 2 * (k : ℤ) < (p : ℤ) := by omega
  have hq_pos : 0 < q := by nlinarith
  have hq_lt : q < 1 := by nlinarith
  omega

private lemma dftAtom_sub_one_mul (p : ℕ) (k : ℕ) (n : ℤ) :
    dftAtom p (k : ℤ) (n - 1) = dftAtom p (k : ℤ) n * (dftAtom p (k : ℤ) 1)⁻¹ := by
  rw [dftAtom_def, dftAtom_def, dftAtom_def, ← Complex.exp_neg, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma dftAtom_period_sub_one_mul {p : ℕ} (hp : 1 ≤ p) (k : ℕ) (n : ℤ) :
    dftAtom p ((p : ℤ) - (k : ℤ)) (n - 1) =
      dftAtom p ((p : ℤ) - (k : ℤ)) n * dftAtom p (k : ℤ) 1 := by
  have : NeZero p := ⟨by omega⟩
  rw [dftAtom_eq_stdAddChar, dftAtom_eq_stdAddChar, dftAtom_eq_stdAddChar,
    ← AddChar.map_add_eq_mul]
  congr 1; simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one, ZMod.natCast_self]; ring

private lemma ccsFreqAt_eq_halfCoprime {p : ℕ} (hp3 : 3 ≤ p) (j : Fin p.totient) :
    ccsFreqAt p hp3 j = halfCoprimeOrderEmb p hp3 ((evenOddEquiv p hp3).symm j).1 := by
  rw [ccsFreqAt_def]; rfl

private lemma exists_isUnit_pairGenBlock_eq {p : ℕ} (hp3 : 3 ≤ p)
    (gen : ∀ N : ℕ, Matrix (Fin N) (Fin p.totient) ℂ)
    (B : Fin (p.totient / 2) → Matrix Bool Bool ℂ)
    (hB : ∀ m, IsUnit (B m))
    (heven : ∀ (N : ℕ) (n : Fin N) (j : Fin p.totient), j.1 % 2 = 0 →
      let m := ((evenOddEquiv p hp3).symm j).1
      let k := halfCoprimeOrderEmb p hp3 m
      gen N n j = dftAtom p (k : ℤ) (n : ℤ) * B m false false +
        dftAtom p ((p : ℤ) - (k : ℤ)) (n : ℤ) * B m true false)
    (hodd : ∀ (N : ℕ) (n : Fin N) (j : Fin p.totient), j.1 % 2 ≠ 0 →
      let m := ((evenOddEquiv p hp3).symm j).1
      let k := halfCoprimeOrderEmb p hp3 m
      gen N n j = dftAtom p (k : ℤ) (n : ℤ) * B m false true +
        dftAtom p ((p : ℤ) - (k : ℤ)) (n : ℤ) * B m true true) :
    ∃ U : Matrix (Fin p.totient) (Fin p.totient) ℂ,
      IsUnit U ∧ ∀ N : ℕ, gen N = fareyGenBlock N p * U := by
  let U := Matrix.reindex (halfPairEquiv p hp3) (evenOddEquiv p hp3) (blockDiag2x2 B)
  refine ⟨U, isUnit_reindex _ _ _ (isUnit_blockDiag2x2 B hB), fun N ↦ ?_⟩
  ext n j
  rw [fareyGenBlock_mul_blockDiag2x2 hp3 B n j]
  have hb : ((evenOddEquiv p hp3).symm j).2 = decide (j.1 % 2 = 1) := rfl
  by_cases hj : j.1 % 2 = 0
  · have hb0 : ((evenOddEquiv p hp3).symm j).2 = false := by
      rw [hb, decide_eq_false_iff_not]; omega
    rw [hb0, heven N n j hj]
  · have hb1 : ((evenOddEquiv p hp3).symm j).2 = true := by
      rw [hb, decide_eq_true_iff]; omega
    rw [hb1, hodd N n j hj]

/-- For $1 \le p$, `occptGenBlock N p = fareyGenBlock N p * U` for an invertible matrix `U`
independent of `N`. -/
theorem exists_isUnit_occptGenBlock_eq {p : ℕ} (hp : 1 ≤ p) :
    ∃ U : Matrix (Fin p.totient) (Fin p.totient) ℂ,
      IsUnit U ∧ ∀ N : ℕ, occptGenBlock N p = fareyGenBlock N p * U := by
  by_cases hp3 : 3 ≤ p
  · let B : Fin (p.totient / 2) → Matrix Bool Bool ℂ :=
      fun _ ↦ twoByTwo 1 (-Complex.I) 1 Complex.I
    refine exists_isUnit_pairGenBlock_eq hp3 (fun N ↦ occptGenBlock N p) B (fun _ ↦
      isUnit_twoByTwo (by
        have hI : (1 : ℂ) * Complex.I - (-Complex.I) * 1 = 2 * Complex.I := by ring
        rw [hI]; exact mul_ne_zero two_ne_zero Complex.I_ne_zero)) ?_ ?_
    · intro N n j hj
      rw [occptGenBlock_apply, dite_eq_left hp3, ite_eq_left hj, ccsFreqAt_eq_halfCoprime hp3 j]
      dsimp only [B]
      rw [twoByTwo_ff, twoByTwo_tf, mul_one, mul_one, ccps1_ofReal_eq_dftAtom_add hp3]
    · intro N n j hj
      rw [occptGenBlock_apply, dite_eq_left hp3, ite_eq_right hj, ccsFreqAt_eq_halfCoprime hp3 j]
      dsimp only [B]
      rw [twoByTwo_ft, twoByTwo_tt, ccps2_ofReal_eq_neg_I_mul_dftAtom_sub hp3]; ring
  · refine ⟨1, isUnit_one, fun N ↦ ?_⟩
    ext n j
    rw [Matrix.mul_one, occptGenBlock_apply, dite_eq_right hp3, fareyGenBlock_le_two N p hp
      (by omega)]

/-- For $1 \le p$, `ccpt1GenBlock N p = fareyGenBlock N p * U` for an invertible matrix `U`
independent of `N`. -/
theorem exists_isUnit_ccpt1GenBlock_eq {p : ℕ} (hp : 1 ≤ p) :
    ∃ U : Matrix (Fin p.totient) (Fin p.totient) ℂ,
      IsUnit U ∧ ∀ N : ℕ, ccpt1GenBlock N p = fareyGenBlock N p * U := by
  by_cases hp3 : 3 ≤ p
  · let B : Fin (p.totient / 2) → Matrix Bool Bool ℂ := fun m ↦
      let ζ := dftAtom p (halfCoprimeOrderEmb p hp3 m : ℤ) 1
      twoByTwo 1 ζ⁻¹ 1 ζ
    refine exists_isUnit_pairGenBlock_eq hp3 (fun N ↦ ccpt1GenBlock N p) B (fun m ↦
      isUnit_twoByTwo (by
        simpa only [one_mul, mul_one] using zeta_sub_inv_ne_zero hp3 m)) ?_ ?_
    · intro N n j hj
      rw [ccpt1GenBlock_apply, dite_eq_left hp3, ite_eq_left hj, ccsFreqAt_eq_halfCoprime hp3 j]
      dsimp only [B]
      rw [twoByTwo_ff, twoByTwo_tf, mul_one, mul_one, ccps1_ofReal_eq_dftAtom_add hp3]
    · intro N n j hj
      rw [ccpt1GenBlock_apply, dite_eq_left hp3, ite_eq_right hj, ccsFreqAt_eq_halfCoprime hp3 j]
      dsimp only [B]
      rw [twoByTwo_ft, twoByTwo_tt, ccps1_ofReal_eq_dftAtom_add hp3,
        dftAtom_sub_one_mul, dftAtom_period_sub_one_mul hp]
  · refine ⟨1, isUnit_one, fun N ↦ ?_⟩
    ext n j
    rw [Matrix.mul_one, ccpt1GenBlock_apply, dite_eq_right hp3, fareyGenBlock_le_two N p hp
      (by omega)]

/-- For $1 \le p$, `ccpt2GenBlock N p = fareyGenBlock N p * U` for an invertible matrix `U`
independent of `N`. -/
theorem exists_isUnit_ccpt2GenBlock_eq {p : ℕ} (hp : 1 ≤ p) :
    ∃ U : Matrix (Fin p.totient) (Fin p.totient) ℂ,
      IsUnit U ∧ ∀ N : ℕ, ccpt2GenBlock N p = fareyGenBlock N p * U := by
  by_cases hp3 : 3 ≤ p
  · let B : Fin (p.totient / 2) → Matrix Bool Bool ℂ := fun m ↦
      let ζ := dftAtom p (halfCoprimeOrderEmb p hp3 m : ℤ) 1
      twoByTwo (-Complex.I) (-Complex.I * ζ⁻¹) Complex.I (Complex.I * ζ)
    refine exists_isUnit_pairGenBlock_eq hp3 (fun N ↦ ccpt2GenBlock N p) B (fun m ↦
      isUnit_twoByTwo (by
        have hdet : (-Complex.I) * (Complex.I * dftAtom p (halfCoprimeOrderEmb p hp3 m : ℤ) 1) -
            (-Complex.I * (dftAtom p (halfCoprimeOrderEmb p hp3 m : ℤ) 1)⁻¹) * Complex.I =
            dftAtom p (halfCoprimeOrderEmb p hp3 m : ℤ) 1 -
              (dftAtom p (halfCoprimeOrderEmb p hp3 m : ℤ) 1)⁻¹ := by
          ring_nf; rw [Complex.I_sq]; ring
        rw [hdet]; exact zeta_sub_inv_ne_zero hp3 m)) ?_ ?_
    · intro N n j hj
      rw [ccpt2GenBlock_apply, dite_eq_left hp3, ite_eq_left hj, ccsFreqAt_eq_halfCoprime hp3 j]
      dsimp only [B]
      rw [twoByTwo_ff, twoByTwo_tf, ccps2_ofReal_eq_neg_I_mul_dftAtom_sub hp3]; ring
    · intro N n j hj
      rw [ccpt2GenBlock_apply, dite_eq_left hp3, ite_eq_right hj, ccsFreqAt_eq_halfCoprime hp3 j]
      dsimp only [B]
      rw [twoByTwo_ft, twoByTwo_tt, ccps2_ofReal_eq_neg_I_mul_dftAtom_sub hp3,
        dftAtom_sub_one_mul, dftAtom_period_sub_one_mul hp]
      ring
  · refine ⟨1, isUnit_one, fun N ↦ ?_⟩
    ext n j
    have hk1 : (1 : ℕ) ∈ ccpsIndexSet p := mem_ccpsIndexSet_iff.mpr (Or.inl ⟨by omega, rfl⟩)
    have hcc := ccps1_eq_ccps2_of_le_two hp (by omega) hk1 (n : ℤ)
    simp only [Nat.cast_one] at hcc
    rw [Matrix.mul_one, ccpt2GenBlock_apply, dite_eq_right hp3,
      fareyGenBlock_le_two N p hp (by omega), hcc]

/-- Block-diagonal matrix over period set $S$ with block `blocks i` on period `periodEmb S i`. -/
def blockDiagPeriodMatrix (S : Finset ℕ)
    (blocks : ∀ i : Fin S.card,
      Matrix (Fin (periodEmb S i).totient) (Fin (periodEmb S i).totient) ℂ) :
    Matrix (Fin (periodSumTotient S)) (Fin (periodSumTotient S)) ℂ :=
  Matrix.of fun J₁ J₂ ↦
    let ij₁ := (periodIndexEquiv S).symm J₁
    let ij₂ := (periodIndexEquiv S).symm J₂
    if h : ij₁.1 = ij₂.1 then blocks ij₁.1 ij₁.2 (Fin.cast (by rw [h]) ij₂.2) else 0

theorem blockDiagPeriodMatrix_def (S : Finset ℕ)
    (blocks : ∀ i : Fin S.card,
      Matrix (Fin (periodEmb S i).totient) (Fin (periodEmb S i).totient) ℂ) :
    blockDiagPeriodMatrix S blocks =
      Matrix.of fun J₁ J₂ ↦
        let ij₁ := (periodIndexEquiv S).symm J₁
        let ij₂ := (periodIndexEquiv S).symm J₂
        if h : ij₁.1 = ij₂.1 then blocks ij₁.1 ij₁.2 (Fin.cast (by rw [h]) ij₂.2) else 0 :=
  by rfl

@[simp]
theorem blockDiagPeriodMatrix_apply_equiv (S : Finset ℕ)
    (blocks : ∀ i : Fin S.card,
      Matrix (Fin (periodEmb S i).totient) (Fin (periodEmb S i).totient) ℂ)
    (i₁ : Fin S.card) (j₁ : Fin (periodEmb S i₁).totient)
    (i₂ : Fin S.card) (j₂ : Fin (periodEmb S i₂).totient) :
    blockDiagPeriodMatrix S blocks (periodIndexEquiv S ⟨i₁, j₁⟩) (periodIndexEquiv S ⟨i₂, j₂⟩) =
      if h : i₁ = i₂ then blocks i₁ j₁ (Fin.cast (by rw [h]) j₂) else 0 := by
  rw [blockDiagPeriodMatrix_def, Matrix.of_apply]
  have h1 : (periodIndexEquiv S).symm (periodIndexEquiv S ⟨i₁, j₁⟩) = ⟨i₁, j₁⟩ :=
    (periodIndexEquiv S).symm_apply_apply ⟨i₁, j₁⟩
  have h2 : (periodIndexEquiv S).symm (periodIndexEquiv S ⟨i₂, j₂⟩) = ⟨i₂, j₂⟩ :=
    (periodIndexEquiv S).symm_apply_apply ⟨i₂, j₂⟩
  change (let ij₁ := (periodIndexEquiv S).symm (periodIndexEquiv S ⟨i₁, j₁⟩);
      let ij₂ := (periodIndexEquiv S).symm (periodIndexEquiv S ⟨i₂, j₂⟩);
      if h : ij₁.1 = ij₂.1 then blocks ij₁.1 ij₁.2 (Fin.cast (by rw [h]) ij₂.2) else 0) =
    if h : i₁ = i₂ then blocks i₁ j₁ (Fin.cast (by rw [h]) j₂) else 0
  generalize (periodIndexEquiv S).symm (periodIndexEquiv S ⟨i₁, j₁⟩) = p₁ at h1 ⊢
  generalize (periodIndexEquiv S).symm (periodIndexEquiv S ⟨i₂, j₂⟩) = p₂ at h2 ⊢
  subst h1; subst h2
  rfl

private lemma assemblePeriodDict_mul_blockDiagPeriodMatrix (N : ℕ) (S : Finset ℕ)
    (A : ∀ i : Fin S.card, Matrix (Fin N) (Fin (periodEmb S i).totient) ℂ)
    (U : ∀ i : Fin S.card,
      Matrix (Fin (periodEmb S i).totient) (Fin (periodEmb S i).totient) ℂ) :
    assemblePeriodDict N S A * blockDiagPeriodMatrix S U =
      assemblePeriodDict N S (fun i ↦ A i * U i) := by
  ext n J₂
  obtain ⟨⟨i₂, j₂⟩, rfl⟩ := (periodIndexEquiv S).surjective J₂
  rw [assemblePeriodDict_apply_equiv, Matrix.mul_apply, ← (periodIndexEquiv S).sum_comp,
    Fintype.sum_sigma]
  rw [Finset.sum_eq_single i₂ (fun i _ hne ↦ Finset.sum_eq_zero fun j _ ↦ by
    rw [blockDiagPeriodMatrix_apply_equiv, dite_eq_right hne, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [assemblePeriodDict_apply_equiv, blockDiagPeriodMatrix_apply_equiv, dite_eq_left rfl]
  rfl

private lemma blockDiagPeriodMatrix_mul (S : Finset ℕ)
    (A B : ∀ i : Fin S.card,
      Matrix (Fin (periodEmb S i).totient) (Fin (periodEmb S i).totient) ℂ) :
    blockDiagPeriodMatrix S A * blockDiagPeriodMatrix S B =
      blockDiagPeriodMatrix S (fun i ↦ A i * B i) := by
  ext J₁ J₂
  obtain ⟨⟨i₁, j₁⟩, rfl⟩ := (periodIndexEquiv S).surjective J₁
  obtain ⟨⟨i₂, j₂⟩, rfl⟩ := (periodIndexEquiv S).surjective J₂
  rw [Matrix.mul_apply, ← (periodIndexEquiv S).sum_comp, Fintype.sum_sigma,
    blockDiagPeriodMatrix_apply_equiv]
  rw [Finset.sum_eq_single i₁ (fun i _ hne ↦ Finset.sum_eq_zero fun j _ ↦ by
    rw [blockDiagPeriodMatrix_apply_equiv, dite_eq_right hne.symm, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  by_cases hi : i₁ = i₂
  · subst hi
    rw [dite_eq_left rfl, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [blockDiagPeriodMatrix_apply_equiv, blockDiagPeriodMatrix_apply_equiv,
      dite_eq_left rfl, dite_eq_left rfl]
    rfl
  · rw [dite_eq_right hi]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [blockDiagPeriodMatrix_apply_equiv, blockDiagPeriodMatrix_apply_equiv,
      dite_eq_left rfl, dite_eq_right hi, mul_zero]

private lemma isUnit_blockDiagPeriodMatrix (S : Finset ℕ)
    (U : ∀ i : Fin S.card,
      Matrix (Fin (periodEmb S i).totient) (Fin (periodEmb S i).totient) ℂ)
    (hU : ∀ i, IsUnit (U i)) : IsUnit (blockDiagPeriodMatrix S U) := by
  let V : ∀ i : Fin S.card,
      Matrix (Fin (periodEmb S i).totient) (Fin (periodEmb S i).totient) ℂ := fun i ↦ (U i)⁻¹
  have h_id : ∀ f : (∀ i : Fin S.card,
      Matrix (Fin (periodEmb S i).totient) (Fin (periodEmb S i).totient) ℂ),
      (∀ i, f i = 1) → blockDiagPeriodMatrix S f = 1 := fun f hf ↦ by
    ext J₁ J₂
    obtain ⟨⟨i₁, j₁⟩, rfl⟩ := (periodIndexEquiv S).surjective J₁
    obtain ⟨⟨i₂, j₂⟩, rfl⟩ := (periodIndexEquiv S).surjective J₂
    rw [blockDiagPeriodMatrix_apply_equiv]
    by_cases hi : i₁ = i₂
    · subst hi
      rw [dite_eq_left rfl, Fin.cast_refl, hf i₁, Matrix.one_apply, Matrix.one_apply]
      congr 1; simp
    · rw [dite_eq_right hi, Matrix.one_apply, ite_eq_right]
      intro heq
      have hfst := congrArg Sigma.fst ((periodIndexEquiv S).injective heq)
      exact False.elim (hi hfst)
  have h1 : blockDiagPeriodMatrix S U * blockDiagPeriodMatrix S V = 1 := by
    rw [blockDiagPeriodMatrix_mul]
    exact h_id _ fun i ↦
      Matrix.mul_nonsing_inv (U i) ((Matrix.isUnit_iff_isUnit_det _).mp (hU i))
  have h2 : blockDiagPeriodMatrix S V * blockDiagPeriodMatrix S U = 1 := by
    rw [blockDiagPeriodMatrix_mul]
    exact h_id _ fun i ↦
      Matrix.nonsing_inv_mul (U i) ((Matrix.isUnit_iff_isUnit_det _).mp (hU i))
  exact ⟨⟨blockDiagPeriodMatrix S U, blockDiagPeriodMatrix S V, h1, h2⟩, rfl⟩

private lemma exists_isUnit_assemble_eq {S : Finset ℕ}
    (gen : ∀ N : ℕ, ∀ p : ℕ, Matrix (Fin N) (Fin p.totient) ℂ)
    (hgen : ∀ i : Fin S.card, ∃ U : Matrix (Fin (periodEmb S i).totient)
      (Fin (periodEmb S i).totient) ℂ, IsUnit U ∧
      ∀ N : ℕ, gen N (periodEmb S i) = fareyGenBlock N (periodEmb S i) * U) :
    ∃ U : Matrix (Fin (periodSumTotient S)) (Fin (periodSumTotient S)) ℂ,
      IsUnit U ∧ ∀ N : ℕ,
        assemblePeriodDict N S (fun i ↦ gen N (periodEmb S i)) = fareyPeriodDict N S * U := by
  choose U hU heq using hgen
  refine ⟨blockDiagPeriodMatrix S U, isUnit_blockDiagPeriodMatrix S U hU, fun N ↦ ?_⟩
  rw [fareyPeriodDict_def, assemblePeriodDict_mul_blockDiagPeriodMatrix]
  congr 1; funext i; exact heq i N

/-- `rptPeriodDict N S = fareyPeriodDict N S * U` for an invertible `U` independent of `N`. -/
theorem exists_isUnit_rptPeriodDict_eq {S : Finset ℕ} (hS : ∀ p ∈ S, 1 ≤ p) :
    ∃ U : Matrix (Fin (periodSumTotient S)) (Fin (periodSumTotient S)) ℂ,
      IsUnit U ∧ ∀ N : ℕ, rptPeriodDict N S = fareyPeriodDict N S * U := by
  simp_rw [rptPeriodDict_def]
  exact exists_isUnit_assemble_eq rptGenBlock fun i ↦
    exists_isUnit_rptGenBlock_eq (periodEmb_pos hS i)

/-- `ccpt1PeriodDict N S = fareyPeriodDict N S * U` for an invertible `U` independent of `N`. -/
theorem exists_isUnit_ccpt1PeriodDict_eq {S : Finset ℕ} (hS : ∀ p ∈ S, 1 ≤ p) :
    ∃ U : Matrix (Fin (periodSumTotient S)) (Fin (periodSumTotient S)) ℂ,
      IsUnit U ∧ ∀ N : ℕ, ccpt1PeriodDict N S = fareyPeriodDict N S * U := by
  simp_rw [ccpt1PeriodDict_def]
  exact exists_isUnit_assemble_eq ccpt1GenBlock fun i ↦
    exists_isUnit_ccpt1GenBlock_eq (periodEmb_pos hS i)

/-- `ccpt2PeriodDict N S = fareyPeriodDict N S * U` for an invertible `U` independent of `N`. -/
theorem exists_isUnit_ccpt2PeriodDict_eq {S : Finset ℕ} (hS : ∀ p ∈ S, 1 ≤ p) :
    ∃ U : Matrix (Fin (periodSumTotient S)) (Fin (periodSumTotient S)) ℂ,
      IsUnit U ∧ ∀ N : ℕ, ccpt2PeriodDict N S = fareyPeriodDict N S * U := by
  simp_rw [ccpt2PeriodDict_def]
  exact exists_isUnit_assemble_eq ccpt2GenBlock fun i ↦
    exists_isUnit_ccpt2GenBlock_eq (periodEmb_pos hS i)

/-- `occptPeriodDict N S = fareyPeriodDict N S * U` for an invertible `U` independent of `N`. -/
theorem exists_isUnit_occptPeriodDict_eq {S : Finset ℕ} (hS : ∀ p ∈ S, 1 ≤ p) :
    ∃ U : Matrix (Fin (periodSumTotient S)) (Fin (periodSumTotient S)) ℂ,
      IsUnit U ∧ ∀ N : ℕ, occptPeriodDict N S = fareyPeriodDict N S * U := by
  simp_rw [occptPeriodDict_def]
  exact exists_isUnit_assemble_eq occptGenBlock fun i ↦
    exists_isUnit_occptGenBlock_eq (periodEmb_pos hS i)

private lemma rank_eq_of_eq_mul_isUnit {N M : ℕ} {D F : Matrix (Fin N) (Fin M) ℂ}
    {U : Matrix (Fin M) (Fin M) ℂ} (hU : IsUnit U) (hD : D = F * U) :
    D.rank = F.rank := by
  rw [hD]
  exact Matrix.rank_mul_eq_left_of_det_ne_zero U F ((Matrix.isUnit_iff_isUnit_det U).mp hU).ne_zero

private lemma injective_conjTranspose_of_eq_mul_isUnit {N M : ℕ} {D F : Matrix (Fin N) (Fin M) ℂ}
    {U : Matrix (Fin M) (Fin M) ℂ} (hU : IsUnit U) (hD : D = F * U)
    (hF : Function.Injective Fᴴ.mulVec) :
    Function.Injective Dᴴ.mulVec := by
  obtain ⟨u, hu⟩ := hU
  have hUH_inj : Function.Injective Uᴴ.mulVec := by
    intro x y hxy
    have hmul := congrArg (((↑u⁻¹ : Matrix (Fin M) (Fin M) ℂ)ᴴ).mulVec) hxy
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hu, ← Matrix.conjTranspose_mul,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.conjTranspose_one,
      Matrix.one_mulVec, Matrix.one_mulVec] at hmul
  rw [hD, Matrix.conjTranspose_mul]
  intro x y hxy
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hxy
  exact hF (hUH_inj hxy)

private lemma surjective_mulVec_of_eq_mul_isUnit {N M : ℕ} {D F : Matrix (Fin N) (Fin M) ℂ}
    {U : Matrix (Fin M) (Fin M) ℂ} (hU : IsUnit U) (hD : D = F * U)
    (hF : Function.Surjective F.mulVec) :
    Function.Surjective D.mulVec := by
  obtain ⟨u, hu⟩ := hU
  intro x
  obtain ⟨y, hy⟩ := hF x
  refine ⟨(↑u⁻¹ : Matrix (Fin M) (Fin M) ℂ) *ᵥ y, ?_⟩
  rw [hD, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← hu, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, Matrix.mul_one, hy]

/-- When $N \le \hat{N}$, `rptPeriodDict N S` has full row rank $N$. -/
theorem rank_rptPeriodDict {N : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, 1 ≤ p) (hle : N ≤ periodSumTotient S) :
    (rptPeriodDict N S).rank = N := by
  obtain ⟨U, hU, hD⟩ := exists_isUnit_rptPeriodDict_eq hS
  rw [rank_eq_of_eq_mul_isUnit hU (hD N), rank_fareyPeriodDict hS hle]

/-- When $N \le \hat{N}$, `(rptPeriodDict N S)ᴴ.mulVec` is injective. -/
theorem injective_conjTranspose_rptPeriodDict_mulVec {N : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, 1 ≤ p) (hle : N ≤ periodSumTotient S) :
    Function.Injective (rptPeriodDict N S)ᴴ.mulVec := by
  obtain ⟨U, hU, hD⟩ := exists_isUnit_rptPeriodDict_eq hS
  exact injective_conjTranspose_of_eq_mul_isUnit hU (hD N)
    (injective_conjTranspose_fareyPeriodDict_mulVec hS hle)

/-- When $N \le \hat{N}$, `(rptPeriodDict N S).mulVec` is surjective. -/
theorem surjective_rptPeriodDict_mulVec {N : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, 1 ≤ p) (hle : N ≤ periodSumTotient S) :
    Function.Surjective (rptPeriodDict N S).mulVec := by
  obtain ⟨U, hU, hD⟩ := exists_isUnit_rptPeriodDict_eq hS
  exact surjective_mulVec_of_eq_mul_isUnit hU (hD N) (surjective_fareyPeriodDict_mulVec hS hle)

/-- When $N \le \hat{N}$, `ccpt1PeriodDict N S` has full row rank $N$. -/
theorem rank_ccpt1PeriodDict {N : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, 1 ≤ p) (hle : N ≤ periodSumTotient S) :
    (ccpt1PeriodDict N S).rank = N := by
  obtain ⟨U, hU, hD⟩ := exists_isUnit_ccpt1PeriodDict_eq hS
  rw [rank_eq_of_eq_mul_isUnit hU (hD N), rank_fareyPeriodDict hS hle]

/-- When $N \le \hat{N}$, `(ccpt1PeriodDict N S)ᴴ.mulVec` is injective. -/
theorem injective_conjTranspose_ccpt1PeriodDict_mulVec {N : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, 1 ≤ p) (hle : N ≤ periodSumTotient S) :
    Function.Injective (ccpt1PeriodDict N S)ᴴ.mulVec := by
  obtain ⟨U, hU, hD⟩ := exists_isUnit_ccpt1PeriodDict_eq hS
  exact injective_conjTranspose_of_eq_mul_isUnit hU (hD N)
    (injective_conjTranspose_fareyPeriodDict_mulVec hS hle)

/-- When $N \le \hat{N}$, `(ccpt1PeriodDict N S).mulVec` is surjective. -/
theorem surjective_ccpt1PeriodDict_mulVec {N : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, 1 ≤ p) (hle : N ≤ periodSumTotient S) :
    Function.Surjective (ccpt1PeriodDict N S).mulVec := by
  obtain ⟨U, hU, hD⟩ := exists_isUnit_ccpt1PeriodDict_eq hS
  exact surjective_mulVec_of_eq_mul_isUnit hU (hD N) (surjective_fareyPeriodDict_mulVec hS hle)

/-- When $N \le \hat{N}$, `ccpt2PeriodDict N S` has full row rank $N$. -/
theorem rank_ccpt2PeriodDict {N : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, 1 ≤ p) (hle : N ≤ periodSumTotient S) :
    (ccpt2PeriodDict N S).rank = N := by
  obtain ⟨U, hU, hD⟩ := exists_isUnit_ccpt2PeriodDict_eq hS
  rw [rank_eq_of_eq_mul_isUnit hU (hD N), rank_fareyPeriodDict hS hle]

/-- When $N \le \hat{N}$, `(ccpt2PeriodDict N S)ᴴ.mulVec` is injective. -/
theorem injective_conjTranspose_ccpt2PeriodDict_mulVec {N : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, 1 ≤ p) (hle : N ≤ periodSumTotient S) :
    Function.Injective (ccpt2PeriodDict N S)ᴴ.mulVec := by
  obtain ⟨U, hU, hD⟩ := exists_isUnit_ccpt2PeriodDict_eq hS
  exact injective_conjTranspose_of_eq_mul_isUnit hU (hD N)
    (injective_conjTranspose_fareyPeriodDict_mulVec hS hle)

/-- When $N \le \hat{N}$, `(ccpt2PeriodDict N S).mulVec` is surjective. -/
theorem surjective_ccpt2PeriodDict_mulVec {N : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, 1 ≤ p) (hle : N ≤ periodSumTotient S) :
    Function.Surjective (ccpt2PeriodDict N S).mulVec := by
  obtain ⟨U, hU, hD⟩ := exists_isUnit_ccpt2PeriodDict_eq hS
  exact surjective_mulVec_of_eq_mul_isUnit hU (hD N) (surjective_fareyPeriodDict_mulVec hS hle)

/-- When $N \le \hat{N}$, `occptPeriodDict N S` has full row rank $N$. -/
theorem rank_occptPeriodDict {N : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, 1 ≤ p) (hle : N ≤ periodSumTotient S) :
    (occptPeriodDict N S).rank = N := by
  obtain ⟨U, hU, hD⟩ := exists_isUnit_occptPeriodDict_eq hS
  rw [rank_eq_of_eq_mul_isUnit hU (hD N), rank_fareyPeriodDict hS hle]

/-- When $N \le \hat{N}$, `(occptPeriodDict N S)ᴴ.mulVec` is injective. -/
theorem injective_conjTranspose_occptPeriodDict_mulVec {N : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, 1 ≤ p) (hle : N ≤ periodSumTotient S) :
    Function.Injective (occptPeriodDict N S)ᴴ.mulVec := by
  obtain ⟨U, hU, hD⟩ := exists_isUnit_occptPeriodDict_eq hS
  exact injective_conjTranspose_of_eq_mul_isUnit hU (hD N)
    (injective_conjTranspose_fareyPeriodDict_mulVec hS hle)

/-- When $N \le \hat{N}$, `(occptPeriodDict N S).mulVec` is surjective. -/
theorem surjective_occptPeriodDict_mulVec {N : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, 1 ≤ p) (hle : N ≤ periodSumTotient S) :
    Function.Surjective (occptPeriodDict N S).mulVec := by
  obtain ⟨U, hU, hD⟩ := exists_isUnit_occptPeriodDict_eq hS
  exact surjective_mulVec_of_eq_mul_isUnit hU (hD N) (surjective_fareyPeriodDict_mulVec hS hle)

end Papers.arxiv_2107_06173
