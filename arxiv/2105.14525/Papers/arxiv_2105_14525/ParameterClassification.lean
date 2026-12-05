module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Braun, Dean Crnković, Maarten De
   Boeck, Vedrana Mikulić Crnković, Andrea Švob, "q-analogs of strongly regular graphs",
   arXiv:2105.14525, https://arxiv.org/abs/2105.14525, DOI:
   https://doi.org/10.1016/j.laa.2023.11.001. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.BilinearForm.NullPolarity
public import PaperLib.LinearAlgebra.Projectivization.Spread
public import Papers.arxiv_2105_14525.QGraph

import Mathlib.Tactic.Ring

/-!
# Parameter Classification and Symplectic Characterization of Strongly Regular `q`-ary Graphs

Formalizes the three-family parameter classification and symplectic polarity characterization from
Section 4 of Braun, Crnković, De Boeck, Mikulić Crnković, and Švob, *q-analogs of strongly regular
graphs* (`arXiv:2105.14525`), proved under standard Lean axioms on `QGraph`,
`Projectivization.IsSpread`, `LinearMap.BilinForm.IsNullPolarity`, and `LinearMap.BilinForm`.

## Main declarations & source correspondence (`main.tex`)

- Gaussian binomial ratio helper: `qBinom_one_right_eq_div`, `qBinom_card_one_right_eq_div`.
- `` (L296–325): `srg_numbers` — every `E ∈ SRG(v, k, l, μ; q)` (`0 < v`)
  either arises as `QGraph.ofSpread S` for a `(k + 1)`-spread `S`, satisfies `v - 2 = k`, `2 ≤ k`,
  and `l + 2 = μ = (q ^ k - 1) / (q - 1)`, or has parameters `(v, k, l, μ) = (5, 2, q - 1, 1)`.
- `` (L327–332): `edge_le_or_finrank_inf_eq_one`,
  `all_or_existsUnique_neighborVertices_of_mem_edgeSet`,
  `isNullPolarity_neighborSubmodule_of_isSRGWith`, and `eq_ofSymplecticForm_of_isSRGWith` — every
  `E ∈ SRG(k + 2, k, μ - 2, μ; q)` with `2 ≤ μ` and `μ = (q ^ k - 1) / (q - 1)` satisfies the
  one-or-all hyperplane incidence property, induces a null polarity via `E.neighborSubmodule`, has
  `Even (k + 2)` and `4 ≤ k + 2`, and equals `QGraph.ofSymplecticForm B` for a nondegenerate
  alternating bilinear form `B`.
-/

public section

namespace Papers.arxiv_2105_14525

section ArithmeticHelpers

/-- Closed-form quotient expression `(q ^ k - 1) / (q - 1)` for the Gaussian binomial coefficient
`qBinom q k 1` when `2 ≤ q`. -/
theorem qBinom_one_right_eq_div {q k : ℕ} (hq : 2 ≤ q) :
    qBinom q k 1 = (q ^ k - 1) / (q - 1) := by
  rw [← qBinom_one_right_mul_sub_one q k, Nat.mul_div_cancel _ (by omega)]

/-- Over any finite field `F`, `qBinom (Fintype.card F) k 1` equals
`(Fintype.card F ^ k - 1) / (Fintype.card F - 1)`. -/
theorem qBinom_card_one_right_eq_div (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    qBinom (Fintype.card F) k 1 = (Fintype.card F ^ k - 1) / (Fintype.card F - 1) :=
  qBinom_one_right_eq_div Fintype.one_lt_card

private lemma qBinom_two_one (q : ℕ) : qBinom q 2 1 = q + 1 := by
  rw [qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, add_comm]

private lemma qBinom_one_right_strictMono {q : ℕ} (hq : 2 ≤ q) :
    StrictMono (fun n ↦ qBinom q n 1) := by
  intro m n hmn
  have hpow : q ^ m < q ^ n := Nat.pow_lt_pow_right (by omega) hmn
  have hm1 : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
  have hmul : qBinom q m 1 * (q - 1) < qBinom q n 1 * (q - 1) := by
    rw [qBinom_one_right_mul_sub_one, qBinom_one_right_mul_sub_one]
    omega
  by_contra! hle
  have hle_mul := Nat.mul_le_mul_right (q - 1) hle
  omega

private lemma qBinom_int_mul_sub_one (q n : ℕ) (hq : 1 ≤ q) :
    ((qBinom q n 1 : ℕ) : ℤ) * ((q : ℤ) - 1) = (q : ℤ) ^ n - 1 := by
  have hnat := qBinom_one_right_mul_sub_one q n
  have h1 : 1 ≤ q ^ n := Nat.one_le_pow n q hq
  zify [hq, h1] at hnat
  exact hnat

private lemma coprime_pow_sub_one {q a : ℕ} (hq : 1 ≤ q) (ha : 1 ≤ a) :
    Nat.Coprime q (q ^ a - 1) := by
  rw [Nat.Coprime]
  have hdvd_q : q.gcd (q ^ a - 1) ∣ q := Nat.gcd_dvd_left q (q ^ a - 1)
  have hdvd_pow : q.gcd (q ^ a - 1) ∣ q ^ a := by
    have hpow : q ^ a = q * q ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel ha]
    conv_rhs => rw [hpow]
    exact dvd_mul_of_dvd_left hdvd_q _
  have hdvd_sub : q.gcd (q ^ a - 1) ∣ q ^ a - (q ^ a - 1) :=
    Nat.dvd_sub hdvd_pow (Nat.gcd_dvd_right q (q ^ a - 1))
  have hdiff : q ^ a - (q ^ a - 1) = 1 := by
    have h1 : 1 ≤ q ^ a := Nat.one_le_pow a q hq
    omega
  rw [hdiff] at hdvd_sub
  exact Nat.dvd_one.mp hdvd_sub

private lemma eq_of_pow_mul_eq_pow_mul {q a b c d m r : ℕ} (hq : 2 ≤ q)
    (heq : q ^ (a + 1) * ((q ^ c - 1) * (q ^ d - 1)) =
      q ^ (b + 1) * ((q ^ m - 1) * (q ^ r - 1)))
    (hc : 1 ≤ c) (hd : 1 ≤ d) (hm : 1 ≤ m) (hr : 1 ≤ r) : a = b := by
  have hq1 : 1 ≤ q := by omega
  have hcop_a : Nat.Coprime (q ^ (a + 1)) ((q ^ m - 1) * (q ^ r - 1)) :=
    ((coprime_pow_sub_one hq1 hm).mul_right (coprime_pow_sub_one hq1 hr)).pow_left (a + 1)
  have hcop_b : Nat.Coprime (q ^ (b + 1)) ((q ^ c - 1) * (q ^ d - 1)) :=
    ((coprime_pow_sub_one hq1 hc).mul_right (coprime_pow_sub_one hq1 hd)).pow_left (b + 1)
  have hdvd1 : q ^ (a + 1) ∣ q ^ (b + 1) :=
    hcop_a.dvd_of_dvd_mul_right ⟨(q ^ c - 1) * (q ^ d - 1), heq.symm⟩
  have hdvd2 : q ^ (b + 1) ∣ q ^ (a + 1) :=
    hcop_b.dvd_of_dvd_mul_right ⟨(q ^ m - 1) * (q ^ r - 1), heq⟩
  have hpow_eq : q ^ (a + 1) = q ^ (b + 1) := Nat.dvd_antisymm hdvd1 hdvd2
  have hab1 : a + 1 = b + 1 := Nat.pow_right_injective hq hpow_eq
  omega

private lemma not_two_le_gap_of_eq2 {q k m g : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) (hm : 2 ≤ m)
    (hg : 2 ≤ g) (heq2 : (q ^ k - 1) * (q - 1) = (q ^ m - 1) * (q ^ g - 1)) : False := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨g', rfl⟩ := Nat.exists_eq_add_of_le hg
  have hq1 : 1 ≤ q := by omega
  have hpow_ge (n : ℕ) : 1 ≤ q ^ n := Nat.one_le_pow n q hq1
  have hint : ((q : ℤ) ^ (2 + k') - 1) * ((q : ℤ) - 1) =
      ((q : ℤ) ^ (2 + m') - 1) * ((q : ℤ) ^ (2 + g') - 1) := by
    zify [hq1, hpow_ge (2 + k'), hpow_ge (2 + m'), hpow_ge (2 + g')] at heq2
    exact heq2
  have hdiv_q :
      (q : ℤ) * ((q : ℤ) ^ (2 + k') - (q : ℤ) * (q : ℤ) ^ k' - 1) =
        (q : ℤ) * ((q : ℤ) ^ 3 * (q : ℤ) ^ m' * (q : ℤ) ^ g' -
          (q : ℤ) * (q : ℤ) ^ m' - (q : ℤ) * (q : ℤ) ^ g') := by
    have hring :
        ((q : ℤ) * ((q : ℤ) ^ (2 + k') - (q : ℤ) * (q : ℤ) ^ k' - 1) + 1) -
          ((q : ℤ) * ((q : ℤ) ^ 3 * (q : ℤ) ^ m' * (q : ℤ) ^ g' -
            (q : ℤ) * (q : ℤ) ^ m' - (q : ℤ) * (q : ℤ) ^ g') + 1) =
        ((q : ℤ) ^ (2 + k') - 1) * ((q : ℤ) - 1) -
          ((q : ℤ) ^ (2 + m') - 1) * ((q : ℤ) ^ (2 + g') - 1) := by
      simp only [pow_add]
      ring
    linarith
  have hq_ne0 : (q : ℤ) ≠ 0 := by omega
  have hreduced := mul_left_cancel₀ hq_ne0 hdiv_q
  have hdvd : (q : ℤ) ∣ 1 := by
    refine ⟨(q : ℤ) * (q : ℤ) ^ k' - (q : ℤ) ^ k' -
      ((q : ℤ) ^ 2 * (q : ℤ) ^ m' * (q : ℤ) ^ g' - (q : ℤ) ^ m' - (q : ℤ) ^ g'), ?_⟩
    have hring2 :
        (q : ℤ) * ((q : ℤ) * (q : ℤ) ^ k' - (q : ℤ) ^ k' -
          ((q : ℤ) ^ 2 * (q : ℤ) ^ m' * (q : ℤ) ^ g' - (q : ℤ) ^ m' - (q : ℤ) ^ g')) - 1 =
        ((q : ℤ) ^ (2 + k') - (q : ℤ) * (q : ℤ) ^ k' - 1) -
          ((q : ℤ) ^ 3 * (q : ℤ) ^ m' * (q : ℤ) ^ g' -
            (q : ℤ) * (q : ℤ) ^ m' - (q : ℤ) * (q : ℤ) ^ g') := by
      simp only [pow_add]
      ring
    linarith
  have hnat : q ∣ 1 := Int.ofNat_dvd.mp hdvd
  have hle1 : q ≤ 1 := Nat.le_of_dvd (by omega) hnat
  omega

end ArithmeticHelpers

section SubspaceAndSpreadHelpers

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W]

private lemma exists_finrank_one_of_pos (hv : 0 < Module.finrank F W) :
    ∃ X : Submodule F W, Module.finrank F X = 1 := by
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := F) hv
  obtain ⟨w, hw0⟩ := exists_ne (0 : W)
  exact ⟨F ∙ w, finrank_span_singleton hw0⟩

private lemma exists_finrank_one_not_le {U : Submodule F W}
    (hU : Module.finrank F U < Module.finrank F W) :
    ∃ Z : Submodule F W, Module.finrank F Z = 1 ∧ ¬ Z ≤ U := by
  have hne_top : U ≠ ⊤ := fun htop ↦ by
    rw [htop, finrank_top] at hU
    omega
  have hex : ∃ w : W, w ∉ U := by
    by_contra! hall
    exact hne_top (Submodule.eq_top_iff'.mpr hall)
  obtain ⟨w, hwU⟩ := hex
  have hw0 : w ≠ 0 := fun h0 ↦ hwU (h0 ▸ U.zero_mem)
  exact ⟨F ∙ w, finrank_span_singleton hw0, fun hle ↦
    hwU (hle (Submodule.mem_span_singleton_self w))⟩

private lemma isSpread_singleton_top {t : ℕ} (hdim : Module.finrank F W = t) :
    Projectivization.IsSpread t ({(⊤ : Submodule F W)} : Set (Submodule F W)) := by
  rw [Projectivization.isSpread_iff, Projectivization.isPartialSpread_iff]
  refine ⟨⟨?_, Set.pairwise_singleton _ _⟩,
    fun _ _ ↦ ⟨⊤, Set.mem_singleton _, Submodule.mem_top⟩⟩
  rintro U rfl
  rw [finrank_top, hdim]

variable [FiniteDimensional F W]

private lemma exists_finrank_one_le_ne {U X : Submodule F W} (hX : Module.finrank F X = 1)
    (hU : 2 ≤ Module.finrank F U) :
    ∃ Y : Submodule F W, Module.finrank F Y = 1 ∧ Y ≤ U ∧ Y ≠ X := by
  have hnot_le : ¬ U ≤ X := fun hle ↦ by
    have := Submodule.finrank_mono hle
    omega
  obtain ⟨w, hwU, hwX⟩ := Set.not_subset.mp hnot_le
  have hw0 : w ≠ 0 := fun h0 ↦ hwX (h0 ▸ X.zero_mem)
  refine ⟨F ∙ w, finrank_span_singleton hw0, (Submodule.span_singleton_le_iff_mem w U).mpr hwU,
    fun heq ↦ hwX (heq ▸ Submodule.mem_span_singleton_self w)⟩

private lemma isSpread_vertexSet : Projectivization.IsSpread 1 (QGraph.vertexSet F W) := by
  rw [Projectivization.isSpread_iff, Projectivization.isPartialSpread_iff]
  refine ⟨⟨fun _ hU ↦ QGraph.mem_vertexSet_iff.mp hU, fun X hX Y hY hne ↦ ?_⟩, fun w hw0 ↦
    ⟨F ∙ w, QGraph.mem_vertexSet_iff.mpr (finrank_span_singleton hw0),
      Submodule.mem_span_singleton_self w⟩⟩
  rw [Submodule.disjoint_def]
  intro w hwX hwY
  by_contra hw0
  have hspanX : (F ∙ w) = X := Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem w X).mpr hwX)
    ((finrank_span_singleton hw0).trans (QGraph.mem_vertexSet_iff.mp hX).symm)
  have hspanY : (F ∙ w) = Y := Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem w Y).mpr hwY)
    ((finrank_span_singleton hw0).trans (QGraph.mem_vertexSet_iff.mp hY).symm)
  exact hne (hspanX.symm.trans hspanY)

private lemma ofSpread_of_neighborSubmodule_mem_spread [Fintype F] {E : QGraph F W} {v k : ℕ}
    (h : E.IsRGWith v k) {S : Set (Submodule F W)} (hS : Projectivization.IsSpread (k + 1) S)
    (hN : ∀ X : Submodule F W, Module.finrank F X = 1 → E.neighborSubmodule X ∈ S) :
    Projectivization.IsSpread (k + 1) S ∧
      S.ncard * (Fintype.card F ^ (k + 1) - 1) = Fintype.card F ^ v - 1 ∧
      E = QGraph.ofSpread S := by
  have hcard : S.ncard * (Fintype.card F ^ (k + 1) - 1) = Fintype.card F ^ v - 1 := by
    have hsp := (Projectivization.isSpread_iff_ncard_mul_eq hS.1).mp hS
    rwa [h.finrank_eq] at hsp
  have huniq : ∀ {X U : Submodule F W}, Module.finrank F X = 1 → U ∈ S →
      (X ≤ U ↔ U = E.neighborSubmodule X) := by
    intro X U hX hUS
    refine ⟨fun hXU ↦ ?_, fun hEq ↦ hEq ▸ QGraph.self_le_neighborSubmodule hX⟩
    have hXbot : X ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hX; omega
    obtain ⟨x, hxX, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hXbot
    by_contra hne
    have hdisj := (Projectivization.isPartialSpread_iff.mp
      (Projectivization.isSpread_iff.mp hS).1).2 hUS (hN X hX) hne
    exact hx0 (Submodule.disjoint_def.mp hdisj x (hXU hxX)
      (QGraph.self_le_neighborSubmodule hX hxX))
  refine ⟨hS, hcard, QGraph.ext (Set.ext fun e ↦ ?_)⟩
  by_cases he2 : Module.finrank F e = 2
  · obtain ⟨X, Y, hX, hY, hne, -, -, rfl⟩ :=
      QGraph.exists_finrank_one_sup_eq_of_finrank_eq_two he2
    rw [h.isRegular.sup_mem_edgeSet_iff hX hY hne, QGraph.mem_ofSpread_edgeSet_iff]
    refine ⟨fun hYX ↦ ⟨he2, E.neighborSubmodule X, hN X hX,
      sup_le (QGraph.self_le_neighborSubmodule hX) hYX⟩, fun ⟨_, U, hUS, hle⟩ ↦ ?_⟩
    have hUEq : U = E.neighborSubmodule X := (huniq hX hUS).mp (le_sup_left.trans hle)
    exact hUEq ▸ le_sup_right.trans hle
  · exact ⟨fun he ↦ (he2 (E.finrank_eq_two e he)).elim,
      fun he ↦ (he2 (QGraph.mem_ofSpread_edgeSet_iff.mp he).1).elim⟩

end SubspaceAndSpreadHelpers

section ParameterClassification

variable {F W : Type*} [Field F] [Fintype F] [AddCommGroup W] [Module F W] [FiniteDimensional F W]

private lemma spread_of_finrank_inf_eq_succ {E : QGraph F W} {v k l : ℕ}
    (h : E.IsSRGWith v k l 0) (hl : qBinom (Fintype.card F) (k + 1) 1 = l + 2) :
    ∃ S : Set (Submodule F W),
      Projectivization.IsSpread (k + 1) S ∧
      S.ncard * (Fintype.card F ^ (k + 1) - 1) = Fintype.card F ^ v - 1 ∧
      E = QGraph.ofSpread S := by
  let q : ℕ := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hmono := qBinom_one_right_strictMono hq
  let S : Set (Submodule F W) :=
    {U : Submodule F W | ∃ X : Submodule F W, Module.finrank F X = 1 ∧ E.neighborSubmodule X = U}
  have hS : Projectivization.IsSpread (k + 1) S := by
    rw [Projectivization.isSpread_iff, Projectivization.isPartialSpread_iff]
    refine ⟨⟨?_, ?_⟩, fun w hw0 ↦ ?_⟩
    · rintro U ⟨X, hX, rfl⟩
      exact h.isRegular.finrank_neighborSubmodule hX
    · rintro U₁ ⟨X₁, hX₁, rfl⟩ U₂ ⟨X₂, hX₂, rfl⟩ hne
      have hXne : X₁ ≠ X₂ := fun hEq ↦ hne (congrArg E.neighborSubmodule hEq)
      have hnadj : ¬ E.Adj X₁ X₂ := fun hadj ↦ by
        have hqb := (h.qBinom_finrank_inf_of_adj hadj).trans hl.symm
        have hdim_inf :
            Module.finrank F ↥(E.neighborSubmodule X₁ ⊓ E.neighborSubmodule X₂) = k + 1 :=
          hmono.injective hqb
        have h1 : E.neighborSubmodule X₁ ⊓ E.neighborSubmodule X₂ = E.neighborSubmodule X₁ :=
          Submodule.eq_of_le_of_finrank_eq inf_le_left
            (hdim_inf.trans (h.isRegular.finrank_neighborSubmodule hX₁).symm)
        have h2 : E.neighborSubmodule X₁ ⊓ E.neighborSubmodule X₂ = E.neighborSubmodule X₂ :=
          Submodule.eq_of_le_of_finrank_eq inf_le_right
            (hdim_inf.trans (h.isRegular.finrank_neighborSubmodule hX₂).symm)
        exact hne (h1.symm.trans h2)
      have hqb0 : qBinom q (Module.finrank F ↥(E.neighborSubmodule X₁ ⊓ E.neighborSubmodule X₂)) 1 =
          qBinom q 0 1 := by
        rw [h.qBinom_finrank_inf_of_not_adj hX₁ hX₂ hXne hnadj, qBinom_zero_left_succ]
      have hdim0 : Module.finrank F ↥(E.neighborSubmodule X₁ ⊓ E.neighborSubmodule X₂) = 0 :=
        hmono.injective hqb0
      exact disjoint_iff.mpr (Submodule.finrank_eq_zero.mp hdim0)
    · have hw1 : Module.finrank F (F ∙ w) = 1 := finrank_span_singleton hw0
      exact ⟨E.neighborSubmodule (F ∙ w), ⟨F ∙ w, hw1, rfl⟩,
        QGraph.self_le_neighborSubmodule hw1 (Submodule.mem_span_singleton_self w)⟩
  exact ⟨S, ofSpread_of_neighborSubmodule_mem_spread h.isRGWith hS fun X hX ↦ ⟨X, hX, rfl⟩⟩

private lemma five_two_of_m_eq_one {E : QGraph F W} {v k l : ℕ}
    (h : E.IsSRGWith v k l 1) (hk2 : 2 ≤ k) (hv : v = 2 * k + 1)
    (hl : qBinom (Fintype.card F) k 1 = l + 2)
    {X₀ Z₀ : Submodule F W} (hX₀ : Module.finrank F X₀ = 1) (hZ₀ : Module.finrank F Z₀ = 1)
    (hX₀Z₀ : X₀ ≠ Z₀) (hnadj₀ : ¬ E.Adj X₀ Z₀)
    (hm1 : Module.finrank F ↥(E.neighborSubmodule X₀ ⊓ E.neighborSubmodule Z₀) = 1) :
    v = 5 ∧ k = 2 ∧ l = Fintype.card F - 1 := by
  let q : ℕ := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hmono := qBinom_one_right_strictMono hq
  have hncard : ((E.neighborVertices X₀ ∩ E.neighborVertices Z₀) \ {X₀, Z₀}).ncard = 1 :=
    h.ncard_sdiff_of_not_adj hX₀ hZ₀ hX₀Z₀ hnadj₀
  obtain ⟨P₁, hP₁_mem⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hncard]; omega)
  rcases hP₁_mem with ⟨⟨hP₁_X₀, hP₁_Z₀⟩, hP₁_not_pair⟩
  have hP₁_ne_X₀ : P₁ ≠ X₀ := fun hEq ↦ hP₁_not_pair (hEq ▸ Set.mem_insert X₀ {Z₀})
  have hP₁_ne_Z₀ : P₁ ≠ Z₀ := fun hEq ↦
    hP₁_not_pair (Set.mem_insert_of_mem X₀ (Set.mem_singleton_iff.mpr hEq))
  have hadj₀₁ : E.Adj X₀ P₁ :=
    (QGraph.mem_neighborVertices_iff.mp hP₁_X₀).2.resolve_left hP₁_ne_X₀
  have hadj₁₂ : E.Adj P₁ Z₀ :=
    ((QGraph.mem_neighborVertices_iff.mp hP₁_Z₀).2.resolve_left hP₁_ne_Z₀).symm
  have hP₁ : Module.finrank F P₁ = 1 := hadj₀₁.finrank_right
  set α₀ := E.neighborSubmodule X₀
  set α₁ := E.neighborSubmodule P₁
  set α₂ := E.neighborSubmodule Z₀
  set U₀ : Submodule F W := α₀ ⊓ α₁
  set U₂ : Submodule F W := α₁ ⊓ α₂
  have hU₀_dim : Module.finrank F U₀ = k :=
    hmono.injective ((h.qBinom_finrank_inf_of_adj hadj₀₁).trans hl.symm)
  have hU₂_dim : Module.finrank F U₂ = k :=
    hmono.injective ((h.qBinom_finrank_inf_of_adj hadj₁₂).trans hl.symm)
  have hsup_le : Module.finrank F ↥(U₀ ⊔ U₂) ≤ k + 1 := by
    have hle : U₀ ⊔ U₂ ≤ α₁ := sup_le inf_le_right inf_le_left
    exact (Submodule.finrank_mono hle).trans_eq (h.isRegular.finrank_neighborSubmodule hP₁)
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U₀ U₂
  have hinf_ge : k - 1 ≤ Module.finrank F ↥(U₀ ⊓ U₂) := by omega
  have hinf_le : Module.finrank F ↥(U₀ ⊓ U₂) ≤ 1 := by
    have hle : U₀ ⊓ U₂ ≤ α₀ ⊓ α₂ :=
      le_inf (inf_le_of_left_le inf_le_left) (inf_le_of_right_le inf_le_right)
    exact (Submodule.finrank_mono hle).trans_eq hm1
  have hk_eq : k = 2 := by omega
  subst hk_eq
  have hl_two : q + 1 = l + 2 := (qBinom_two_one q).symm.trans hl
  exact ⟨by omega, rfl, by omega⟩

/-- Three-family classification of the parameters and structure of strongly regular `q`-ary graphs:
if `E ∈ SRG(v, k, l, μ; q)` with `0 < v`, then either `E = QGraph.ofSpread S` for a `(k + 1)`-spread
`S` of `W`, or `v - 2 = k`, `2 ≤ k`, and `l + 2 = μ = (q ^ k - 1) / (q - 1)`, or
`(v, k, l, μ) = (5, 2, q - 1, 1)`. -/
theorem srg_numbers {E : QGraph F W} {v k l μ : ℕ} (h : E.IsSRGWith v k l μ) (hv : 0 < v) :
    (∃ S : Set (Submodule F W),
      Projectivization.IsSpread (k + 1) S ∧
      S.ncard * (Fintype.card F ^ (k + 1) - 1) = Fintype.card F ^ v - 1 ∧
      E = QGraph.ofSpread S) ∨
    (v - 2 = k ∧ 2 ≤ k ∧ l + 2 = μ ∧
      μ = (Fintype.card F ^ k - 1) / (Fintype.card F - 1)) ∨
    (v = 5 ∧ k = 2 ∧ l = Fintype.card F - 1 ∧ μ = 1) := by
  let q : ℕ := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq1 : 1 ≤ q := by omega
  have hk_le : k + 1 ≤ v := h.isRGWith.add_one_le hv
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · refine Or.inl ⟨QGraph.vertexSet F W,
      ofSpread_of_neighborSubmodule_mem_spread h.isRGWith isSpread_vertexSet fun X hX ↦ ?_⟩
    rw [QGraph.mem_vertexSet_iff]
    exact h.isRegular.finrank_neighborSubmodule hX
  · rcases eq_or_lt_of_le hk_le with hkv | hk_lt
    · refine Or.inl ⟨{⊤}, ofSpread_of_neighborSubmodule_mem_spread h.isRGWith
        (isSpread_singleton_top (h.finrank_eq.trans hkv.symm)) fun X hX ↦ ?_⟩
      rw [Set.mem_singleton_iff]
      exact Submodule.eq_top_of_finrank_eq
        ((h.isRegular.finrank_neighborSubmodule hX).trans (hkv.trans h.finrank_eq.symm))
    · obtain ⟨X₀, hX₀⟩ := exists_finrank_one_of_pos (F := F) (W := W) (h.finrank_eq ▸ hv)
      obtain ⟨Y₀, hY₀, hY₀_le, hY₀_ne⟩ := exists_finrank_one_le_ne hX₀
        (U := E.neighborSubmodule X₀) (by rw [h.isRegular.finrank_neighborSubmodule hX₀]; omega)
      have hadj₀ : E.Adj X₀ Y₀ :=
        (h.isRegular.adj_iff_le_neighborSubmodule hX₀ hY₀ hY₀_ne.symm).mpr hY₀_le
      obtain ⟨Z₀, hZ₀, hZ₀_not_le⟩ := exists_finrank_one_not_le (U := E.neighborSubmodule X₀)
        (by rw [h.isRegular.finrank_neighborSubmodule hX₀, h.finrank_eq]; exact hk_lt)
      have hX₀Z₀ : X₀ ≠ Z₀ := fun hEq ↦ hZ₀_not_le (hEq ▸ QGraph.self_le_neighborSubmodule hX₀)
      have hnadj₀ : ¬ E.Adj X₀ Z₀ := fun hadj ↦
        hZ₀_not_le ((h.isRegular.adj_iff_le_neighborSubmodule hX₀ hZ₀ hX₀Z₀).mp hadj)
      set l_dim : ℕ := Module.finrank F ↥(E.neighborSubmodule X₀ ⊓ E.neighborSubmodule Y₀)
      set m_dim : ℕ := Module.finrank F ↥(E.neighborSubmodule X₀ ⊓ E.neighborSubmodule Z₀)
      have hl_ge : 2 ≤ l_dim := E.two_le_finrank_inf_of_adj hadj₀
      have hl_le : l_dim ≤ k + 1 := (Submodule.finrank_mono inf_le_left).trans_eq
        (h.isRegular.finrank_neighborSubmodule hX₀)
      have hl_qb : qBinom q l_dim 1 = l + 2 := h.qBinom_finrank_inf_of_adj hadj₀
      have hm_qb : qBinom q m_dim 1 = μ :=
        h.qBinom_finrank_inf_of_not_adj hX₀ hZ₀ hX₀Z₀ hnadj₀
      have hcast (n : ℕ) : qBinom (q : ℤ) n 1 = ((qBinom q n 1 : ℕ) : ℤ) := by
        simpa using ((Nat.castRingHom ℤ).map_qBinom q n 1).symm
      have hparam :
          (((qBinom q (k + 1) 1 : ℕ) : ℤ) - 1) * (((qBinom q (k + 1) 1 : ℕ) : ℤ) - 2 - l) =
            (((qBinom q v 1 : ℕ) : ℤ) - ((qBinom q (k + 1) 1 : ℕ) : ℤ)) * μ := by
        have hp := h.param_eq hv
        change (qBinom (q : ℤ) (k + 1) 1 - 1) * (qBinom (q : ℤ) (k + 1) 1 - 2 - l) =
          (qBinom (q : ℤ) v 1 - ((qBinom q (k + 1) 1 : ℕ) : ℤ)) * μ at hp
        rwa [hcast (k + 1), hcast v] at hp
      have hf1 :
          (((qBinom q (k + 1) 1 : ℕ) : ℤ) - 1) * ((q : ℤ) - 1) =
            (q : ℤ) * ((q : ℤ) ^ k - 1) := by
        calc (((qBinom q (k + 1) 1 : ℕ) : ℤ) - 1) * ((q : ℤ) - 1)
            = ((qBinom q (k + 1) 1 : ℕ) : ℤ) * ((q : ℤ) - 1) - ((q : ℤ) - 1) := by ring
          _ = ((q : ℤ) ^ (k + 1) - 1) - ((q : ℤ) - 1) := by
                rw [qBinom_int_mul_sub_one q (k + 1) hq1]
          _ = (q : ℤ) * ((q : ℤ) ^ k - 1) := by rw [pow_succ']; ring
      have hf2 :
          (((qBinom q (k + 1) 1 : ℕ) : ℤ) - ((qBinom q l_dim 1 : ℕ) : ℤ)) * ((q : ℤ) - 1) =
            (q : ℤ) ^ l_dim * ((q : ℤ) ^ (k + 1 - l_dim) - 1) := by
        have hpow_l : (q : ℤ) ^ (k + 1) = (q : ℤ) ^ l_dim * (q : ℤ) ^ (k + 1 - l_dim) := by
          rw [← pow_add, Nat.add_sub_of_le hl_le]
        calc (((qBinom q (k + 1) 1 : ℕ) : ℤ) - ((qBinom q l_dim 1 : ℕ) : ℤ)) * ((q : ℤ) - 1)
            = ((q : ℤ) ^ (k + 1) - 1) - ((q : ℤ) ^ l_dim - 1) := by
                rw [sub_mul, qBinom_int_mul_sub_one q (k + 1) hq1,
                  qBinom_int_mul_sub_one q l_dim hq1]
          _ = (q : ℤ) ^ l_dim * ((q : ℤ) ^ (k + 1 - l_dim) - 1) := by rw [hpow_l]; ring
      have hf3 :
          (((qBinom q v 1 : ℕ) : ℤ) - ((qBinom q (k + 1) 1 : ℕ) : ℤ)) * ((q : ℤ) - 1) =
            (q : ℤ) ^ (k + 1) * ((q : ℤ) ^ (v - k - 1) - 1) := by
        have hpow_v : (q : ℤ) ^ v = (q : ℤ) ^ (k + 1) * (q : ℤ) ^ (v - k - 1) := by
          rw [← pow_add, show (k + 1) + (v - k - 1) = v by omega]
        calc (((qBinom q v 1 : ℕ) : ℤ) - ((qBinom q (k + 1) 1 : ℕ) : ℤ)) * ((q : ℤ) - 1)
            = ((q : ℤ) ^ v - 1) - ((q : ℤ) ^ (k + 1) - 1) := by
                rw [sub_mul, qBinom_int_mul_sub_one q v hq1,
                  qBinom_int_mul_sub_one q (k + 1) hq1]
          _ = (q : ℤ) ^ (k + 1) * ((q : ℤ) ^ (v - k - 1) - 1) := by rw [hpow_v]; ring
      have hf4 : (μ : ℤ) * ((q : ℤ) - 1) = (q : ℤ) ^ m_dim - 1 := by
        have hm_int : ((qBinom q m_dim 1 : ℕ) : ℤ) = (μ : ℤ) := by exact_mod_cast hm_qb
        rw [← hm_int, qBinom_int_mul_sub_one q m_dim hq1]
      have hl_int : ((qBinom q l_dim 1 : ℕ) : ℤ) = (l : ℤ) + 2 := by exact_mod_cast hl_qb
      have heq1_int :
          (q : ℤ) ^ (l_dim + 1) * ((q : ℤ) ^ k - 1) * ((q : ℤ) ^ (k + 1 - l_dim) - 1) =
            (q : ℤ) ^ (k + 1) * ((q : ℤ) ^ m_dim - 1) * ((q : ℤ) ^ (v - k - 1) - 1) := by
        calc (q : ℤ) ^ (l_dim + 1) * ((q : ℤ) ^ k - 1) * ((q : ℤ) ^ (k + 1 - l_dim) - 1)
            = ((q : ℤ) * ((q : ℤ) ^ k - 1)) *
                ((q : ℤ) ^ l_dim * ((q : ℤ) ^ (k + 1 - l_dim) - 1)) := by rw [pow_succ]; ring
          _ = ((((qBinom q (k + 1) 1 : ℕ) : ℤ) - 1) * ((q : ℤ) - 1)) *
                ((((qBinom q (k + 1) 1 : ℕ) : ℤ) - ((qBinom q l_dim 1 : ℕ) : ℤ)) *
                  ((q : ℤ) - 1)) := by rw [← hf1, ← hf2]
          _ = ((((qBinom q (k + 1) 1 : ℕ) : ℤ) - 1) *
                (((qBinom q (k + 1) 1 : ℕ) : ℤ) - 2 - l)) * (((q : ℤ) - 1) * ((q : ℤ) - 1)) := by
                rw [show ((qBinom q (k + 1) 1 : ℕ) : ℤ) - ((qBinom q l_dim 1 : ℕ) : ℤ) =
                  ((qBinom q (k + 1) 1 : ℕ) : ℤ) - 2 - l by omega]; ring
          _ = ((((qBinom q v 1 : ℕ) : ℤ) - ((qBinom q (k + 1) 1 : ℕ) : ℤ)) * μ) *
                (((q : ℤ) - 1) * ((q : ℤ) - 1)) := by rw [hparam]
          _ = ((((qBinom q v 1 : ℕ) : ℤ) - ((qBinom q (k + 1) 1 : ℕ) : ℤ)) * ((q : ℤ) - 1)) *
                ((μ : ℤ) * ((q : ℤ) - 1)) := by ring
          _ = (q : ℤ) ^ (k + 1) * ((q : ℤ) ^ m_dim - 1) * ((q : ℤ) ^ (v - k - 1) - 1) := by
                rw [hf3, hf4]; ring
      have hpow_ge (n : ℕ) : 1 ≤ q ^ n := Nat.one_le_pow n q hq1
      have heq1 :
          q ^ (l_dim + 1) * (q ^ k - 1) * (q ^ (k + 1 - l_dim) - 1) =
            q ^ (k + 1) * (q ^ m_dim - 1) * (q ^ (v - k - 1) - 1) := by
        zify [hpow_ge k, hpow_ge (k + 1 - l_dim), hpow_ge m_dim, hpow_ge (v - k - 1)]
        exact heq1_int
      have hqk_pos : 0 < q ^ k - 1 :=
        Nat.sub_pos_of_lt (one_lt_pow₀ (by omega) (by omega))
      have hqv_pos : 0 < q ^ (v - k - 1) - 1 :=
        Nat.sub_pos_of_lt (one_lt_pow₀ (by omega) (by omega))
      rcases eq_or_lt_of_le hl_le with hl_eq_succ | hl_lt
      · rw [hl_eq_succ, Nat.sub_self, pow_zero, Nat.sub_self, mul_zero] at heq1
        have hqm_zero : q ^ m_dim - 1 = 0 := by
          have hpos1 : 0 < q ^ (k + 1) := Nat.pos_of_ne_zero (by positivity)
          rcases mul_eq_zero.mp heq1.symm with h0 | h0
          · exact (mul_eq_zero.mp h0).resolve_left hpos1.ne'
          · exact absurd h0 hqv_pos.ne'
        have hm0 : m_dim = 0 := by
          by_contra hm_ne
          have : 1 < q ^ m_dim := one_lt_pow₀ (by omega) hm_ne
          omega
        have hμ0 : μ = 0 := by
          rw [← hm_qb, hm0, qBinom_zero_left_succ]
        subst hμ0
        exact Or.inl (spread_of_finrank_inf_eq_succ h (hl_eq_succ ▸ hl_qb))
      · have hql_pos : 0 < q ^ (k + 1 - l_dim) - 1 :=
          Nat.sub_pos_of_lt (one_lt_pow₀ (by omega) (by omega))
        have hm_pos : 1 ≤ m_dim := by
          by_contra! hm0
          have hm_eq0 : m_dim = 0 := by omega
          rw [hm_eq0, pow_zero, Nat.sub_self, mul_zero, zero_mul] at heq1
          have hlhs_pos : 0 < q ^ (l_dim + 1) * (q ^ k - 1) * (q ^ (k + 1 - l_dim) - 1) :=
            Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) hqk_pos) hql_pos
          omega
        have hlk : l_dim = k := eq_of_pow_mul_eq_pow_mul hq
          (by simpa [mul_assoc] using heq1) hk_pos (by omega) hm_pos (by omega)
        have hk2 : 2 ≤ k := hlk ▸ hl_ge
        have heq2 : (q ^ k - 1) * (q - 1) = (q ^ m_dim - 1) * (q ^ (v - k - 1) - 1) := by
          rw [hlk, show k + 1 - k = 1 by omega, pow_one, mul_assoc, mul_assoc] at heq1
          exact Nat.mul_left_cancel (Nat.pos_of_ne_zero (by positivity)) heq1
        rcases eq_or_lt_of_le hm_pos with hm1_symm | hm_gt1
        · have hm1 : m_dim = 1 := hm1_symm.symm
          have hμ1 : μ = 1 := by rw [← hm_qb, hm1, qBinom_self]
          rw [hm1, pow_one, mul_comm (q - 1)] at heq2
          have hpow_sub : q ^ k - 1 = q ^ (v - k - 1) - 1 :=
            Nat.mul_right_cancel (by omega) heq2
          have hpow_eq : q ^ k = q ^ (v - k - 1) := by
            have := hpow_ge k
            have := hpow_ge (v - k - 1)
            omega
          have hkv_eq : k = v - k - 1 := Nat.pow_right_injective hq hpow_eq
          have hv_eq : v = 2 * k + 1 := by omega
          subst hμ1
          rcases five_two_of_m_eq_one h hk2 hv_eq (hlk ▸ hl_qb) hX₀ hZ₀ hX₀Z₀ hnadj₀ hm1 with
            ⟨hv5, hk_two, hl_eq⟩
          exact Or.inr (Or.inr ⟨hv5, hk_two, hl_eq, rfl⟩)
        · have hgap1 : v - k - 1 = 1 := by
            by_contra hne1
            exact not_two_le_gap_of_eq2 hq hk2 hm_gt1 (by omega) heq2
          rw [hgap1, pow_one] at heq2
          have hpow_sub : q ^ k - 1 = q ^ m_dim - 1 :=
            Nat.mul_right_cancel (by omega) heq2
          have hpow_eq : q ^ k = q ^ m_dim := by
            have := hpow_ge k
            have := hpow_ge m_dim
            omega
          have hkm : k = m_dim := Nat.pow_right_injective hq hpow_eq
          have hlμ : l + 2 = μ := by
            rw [← hl_qb, hlk, hkm, hm_qb]
          have hμ_div : μ = (q ^ k - 1) / (q - 1) := by
            rw [← hm_qb, ← hkm, qBinom_one_right_eq_div hq]
          exact Or.inr (Or.inl ⟨by omega, hk2, hlμ, hμ_div⟩)

end ParameterClassification

section SymplecticCharacterization

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W] [FiniteDimensional F W]

/-- Hyperplane incidence property for `E ∈ RG(k + 2, k; q)`: for every `1`-space `P` and every edge
`e ∈ E.edgeSet`, either `e` is contained in `E.neighborSubmodule P` or `e` meets
`E.neighborSubmodule P` in a `1`-dimensional subspace. -/
theorem edge_le_or_finrank_inf_eq_one {E : QGraph F W} {k : ℕ} (h : E.IsRGWith (k + 2) k)
    {P e : Submodule F W} (hP : Module.finrank F P = 1) (he : e ∈ E.edgeSet) :
    e ≤ E.neighborSubmodule P ∨ Module.finrank F ↥(e ⊓ E.neighborSubmodule P) = 1 := by
  have he2 : Module.finrank F e = 2 := E.finrank_eq_two e he
  have hNP : Module.finrank F (E.neighborSubmodule P) = k + 1 :=
    h.isRegular.finrank_neighborSubmodule hP
  have hsup_le : Module.finrank F ↥(e ⊔ E.neighborSubmodule P) ≤ k + 2 :=
    (Submodule.finrank_le (e ⊔ E.neighborSubmodule P)).trans_eq h.finrank_eq
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq e (E.neighborSubmodule P)
  have hinf_le : Module.finrank F ↥(e ⊓ E.neighborSubmodule P) ≤ 2 :=
    (Submodule.finrank_mono inf_le_left).trans_eq he2
  have h1_or_2 : Module.finrank F ↥(e ⊓ E.neighborSubmodule P) = 2 ∨
      Module.finrank F ↥(e ⊓ E.neighborSubmodule P) = 1 := by omega
  rcases h1_or_2 with h2 | h1
  · refine Or.inl (inf_eq_left.mp ?_)
    exact Submodule.eq_of_le_of_finrank_eq inf_le_left (h2.trans he2.symm)
  · exact Or.inr h1

/-- Point-line one-or-all axiom for `E ∈ RG(k + 2, k; q)`: for every vertex `P` and every edge
`e ∈ E.edgeSet`, either all `1`-spaces contained in `e` belong to `E.neighborVertices P`, or there
exists a unique `1`-space contained in `e` belonging to `E.neighborVertices P`. -/
theorem all_or_existsUnique_neighborVertices_of_mem_edgeSet {E : QGraph F W} {k : ℕ}
    (h : E.IsRGWith (k + 2) k) {P e : Submodule F W}
    (hP : Module.finrank F P = 1) (he : e ∈ E.edgeSet) :
    (∀ X : Submodule F W, Module.finrank F X = 1 → X ≤ e → X ∈ E.neighborVertices P) ∨
      ∃! X : Submodule F W, Module.finrank F X = 1 ∧ X ≤ e ∧ X ∈ E.neighborVertices P := by
  by_cases hle : e ≤ E.neighborSubmodule P
  · exact Or.inl fun X hX hXe ↦
      (h.isRegular.le_neighborSubmodule_iff hP hX).mp (hXe.trans hle)
  · have h1 : Module.finrank F ↥(e ⊓ E.neighborSubmodule P) = 1 :=
      (edge_le_or_finrank_inf_eq_one h hP he).resolve_left hle
    refine Or.inr ⟨e ⊓ E.neighborSubmodule P,
      ⟨h1, inf_le_left, (h.isRegular.le_neighborSubmodule_iff hP h1).mp inf_le_right⟩,
      fun Y ⟨hY, hYe, hYN⟩ ↦ ?_⟩
    have hYle : Y ≤ e ⊓ E.neighborSubmodule P :=
      le_inf hYe ((h.isRegular.le_neighborSubmodule_iff hP hY).mpr hYN)
    exact Submodule.eq_of_le_of_finrank_eq hYle (hY.trans h1.symm)

/-- For `E ∈ SRG(k + 2, k, μ - 2, μ; q)` with `2 ≤ μ` and `μ = (q ^ k - 1) / (q - 1)`, the
neighborhood map `E.neighborSubmodule` is a null polarity on `W`. -/
theorem isNullPolarity_neighborSubmodule_of_isSRGWith [Fintype F] {E : QGraph F W} {k μ : ℕ}
    (h : E.IsSRGWith (k + 2) k (μ - 2) μ) (hμ : 2 ≤ μ)
    (hμ_eq : μ = (Fintype.card F ^ k - 1) / (Fintype.card F - 1)) :
    LinearMap.BilinForm.IsNullPolarity E.neighborSubmodule := by
  let q : ℕ := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hmono := qBinom_one_right_strictMono hq
  have hμ_qb : qBinom q k 1 = μ := (qBinom_one_right_eq_div hq).trans hμ_eq.symm
  rw [LinearMap.BilinForm.isNullPolarity_iff]
  refine ⟨fun X hX ↦ ?_, fun X hX ↦ QGraph.self_le_neighborSubmodule hX,
    fun X Y hX hY ↦ h.isRegular.le_neighborSubmodule_comm hX hY,
    fun X Y hX hY hEq ↦ ?_⟩
  · rw [h.isRegular.finrank_neighborSubmodule hX, h.finrank_eq]
  · by_contra hne
    have hYX : Y ≤ E.neighborSubmodule X := hEq ▸ QGraph.self_le_neighborSubmodule hY
    have hadj : E.Adj X Y := (h.isRegular.adj_iff_le_neighborSubmodule hX hY hne).mpr hYX
    have hqb := h.qBinom_finrank_inf_of_adj hadj
    rw [← hEq, inf_idem, h.isRegular.finrank_neighborSubmodule hX,
      show μ - 2 + 2 = μ by omega, ← hμ_qb] at hqb
    have hkk : k + 1 = k := hmono.injective hqb
    omega

/-- Symplectic characterization of strongly regular `q`-ary graphs in the second parameter family:
if `E ∈ SRG(k + 2, k, μ - 2, μ; q)` with `2 ≤ μ` and `μ = (q ^ k - 1) / (q - 1)`, then `k + 2` is
even, `4 ≤ k + 2`, and `E = QGraph.ofSymplecticForm B` for a nondegenerate alternating bilinear form
`B` on `W`. -/
theorem eq_ofSymplecticForm_of_isSRGWith [Fintype F] {E : QGraph F W} {k μ : ℕ}
    (h : E.IsSRGWith (k + 2) k (μ - 2) μ) (hμ : 2 ≤ μ)
    (hμ_eq : μ = (Fintype.card F ^ k - 1) / (Fintype.card F - 1)) :
    Even (k + 2) ∧ 4 ≤ k + 2 ∧
      ∃ B : LinearMap.BilinForm F W, B.IsAlt ∧ B.Nondegenerate ∧ E = QGraph.ofSymplecticForm B := by
  let q : ℕ := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hmono := qBinom_one_right_strictMono hq
  have hμ_qb : qBinom q k 1 = μ := (qBinom_one_right_eq_div hq).trans hμ_eq.symm
  have hk2 : 2 ≤ k := by
    by_contra! hk_lt
    have hk_le1 : k ≤ 1 := by omega
    have hqb_le : qBinom q k 1 ≤ 1 := by
      calc qBinom q k 1 ≤ qBinom q 1 1 := hmono.monotone hk_le1
        _ = 1 := qBinom_self q 1
    omega
  have hNP := isNullPolarity_neighborSubmodule_of_isSRGWith h hμ hμ_eq
  have heven : Even (k + 2) := h.finrank_eq ▸ hNP.even_finrank
  obtain ⟨B, hAlt, hNd, hOrth⟩ :=
    LinearMap.BilinForm.exists_isAlt_nondegenerate_of_isNullPolarity hNP
  refine ⟨heven, by omega, B, hAlt, hNd, QGraph.ext (Set.ext fun e ↦ ?_)⟩
  by_cases he2 : Module.finrank F e = 2
  · obtain ⟨X, Y, hX, hY, hne, -, -, rfl⟩ :=
      QGraph.exists_finrank_one_sup_eq_of_finrank_eq_two he2
    rw [h.isRegular.sup_mem_edgeSet_iff hX hY hne, hOrth X hX,
      ← hAlt.isIsotropic_sup_iff_le_orthogonal hX hY, QGraph.mem_ofSymplecticForm_edgeSet_iff]
    exact ⟨fun hiso ↦ ⟨he2, hiso⟩, fun ⟨_, hiso⟩ ↦ hiso⟩
  · exact ⟨fun he ↦ (he2 (E.finrank_eq_two e he)).elim,
      fun he ↦ (he2 (QGraph.mem_ofSymplecticForm_edgeSet_iff.mp he).1).elim⟩

end SymplecticCharacterization

end Papers.arxiv_2105_14525
