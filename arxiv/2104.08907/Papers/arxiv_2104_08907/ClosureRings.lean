module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surdive Atamewoue Tsafack, Arnaud Fobasso
   Tchinda, Yuming Feng, Selestin Ndjeya, "A non commutative generalization BL-rings",
   arXiv:2104.08907v1, https://arxiv.org/abs/2104.08907v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import Papers.arxiv_2104_08907.MatrixQuotient

/-!
# Prime Ideals, Closure Operations, Baer Rings, and Von Neumann Rings

This module formalizes Sections 3.4–3.6 of Tsafack, Tchinda, Feng, and Ndjeya,
*A non commutative generalization BL-rings* (`arXiv:2104.08907`):

- Prime pseudo BL-rings and maximality of prime double-annihilator ideals
  (Definition 3.17, Proposition 3.18 `\label{prop4}`).
- Pseudo BL-ring structure on comaximally-annihilated ideal subrings `I.toNonUnitalSubring`
  (Proposition 3.19 `\label{prop5}`).
- Closure of pseudo BL-rings under finite direct products, arbitrary direct sums
  `directSumSubring R`, and surjective homomorphic images (Proposition 3.20 `\label{prop3'}`).
- Von Neumann rings (`IsVonNeumannRing`, Definition 3.21 `\label{def5}`), noncommutative Baer
  rings (`IsBaerRing`, Definition 3.22), annihilator containment for disjoint ideals
  (Lemma 3.24 `\label{lem6}`), equivalence of `PBLR-3` and Baer rings in reduced unital rings
  (Proposition 3.25 `\label{prop6}`), relative prelinearity for Baer quotients (Proposition 3.26),
  von Neumann regularity and multiplication-ring property for reduced unital Von Neumann
  rings (Lemma 3.28 `\label{lem7}`), and prime-quotient criterion for a reduced unital
  Von Neumann ring to be a pseudo BL-ring (Proposition 3.29).

## Main declarations

- `Papers.arxiv_2104_08907.annihilator_eq_bot_of_isPrimeRing`,
  `Papers.arxiv_2104_08907.IsPseudoBLRing.isMaximal_of_isPrime_of_forall_doubleAnnihilator`.
- `Papers.arxiv_2104_08907.IsPseudoBLRing.toNonUnitalSubring_of_sup_annihilator_eq_top`.
- `Papers.arxiv_2104_08907.directSumSubring`,
  `Papers.arxiv_2104_08907.IsPseudoBLRing.pi`,
  `Papers.arxiv_2104_08907.IsPseudoBLRing.directSum`,
  `Papers.arxiv_2104_08907.IsPseudoBLRing.of_surjective`.
- `Papers.arxiv_2104_08907.IsVonNeumannRing`, `Papers.arxiv_2104_08907.IsBaerRing`,
  `Papers.arxiv_2104_08907.le_annihilatorL_of_inf_eq_bot`,
  `Papers.arxiv_2104_08907.le_annihilatorR_of_inf_eq_bot`,
  `Papers.arxiv_2104_08907.satisfiesPBLR3_iff_isBaerRing`,
  `Papers.arxiv_2104_08907.IsVonNeumannRing.isMultiplicationRing`,
  `Papers.arxiv_2104_08907.IsVonNeumannRing.isPseudoBLRing_iff`.

## Source correspondence

- `A_Non_Commutative_generalization_BL-ring.tex`
  (`arXiv:2104.08907`):
  - Section 3 (Definition 3.17, `\label{prop4}`, `\label{prop5}`, `\label{prop3'}`):
    `annihilator_eq_bot_of_isPrimeRing`,
    `IsPseudoBLRing.isMaximal_of_isPrime_of_forall_doubleAnnihilator`,
    `IsPseudoBLRing.toNonUnitalSubring_of_sup_annihilator_eq_top`, `directSumSubring`,
    `IsPseudoBLRing.pi`, `IsPseudoBLRing.directSum`, `IsPseudoBLRing.of_surjective`.
  - Section 3 (`\label{def5}`, Definition 3.22, `\label{lem6}`, `\label{prop6}`, Proposition 3.26,
    `\label{lem7}`, Proposition 3.29): `IsVonNeumannRing`, `IsBaerRing`,
    `le_annihilatorL_of_inf_eq_bot`, `le_annihilatorR_of_inf_eq_bot`,
    `satisfiesPBLR3_iff_isBaerRing`, `IsVonNeumannRing.isMultiplicationRing`,
    `IsVonNeumannRing.isPseudoBLRing_iff`.

## Formalization Notes

See `Papers.arxiv_2104_08907.Errata`, `Papers.arxiv_2104_08907.BaerCounterexample`,
`Papers.arxiv_2104_08907.AlgebraCounterexamples`, and `README.md` (`## Formalization Notes`) for
counterexamples explaining the sharp hypotheses in Propositions 3.18, 3.19, 3.26–3.27, Lemma 3.28,
and Proposition 3.29.
-/

@[expose] public section

namespace Papers.arxiv_2104_08907

section PrimeAndIdealSubrings

variable {R : Type*} [NonUnitalRing R]

/-- In a prime ring `R` (`IsPrimeRing R`, Definition 3.17), every nonzero two-sided ideal `J`
has trivial left and right annihilators (`annihilatorL J = ⊥` and `annihilatorR J = ⊥`). -/
theorem annihilator_eq_bot_of_isPrimeRing [IsPrimeRing R] {J : TwoSidedIdeal R} (hJ : J ≠ ⊥) :
    annihilatorL J = ⊥ ∧ annihilatorR J = ⊥ := by
  have hp : (⊥ : TwoSidedIdeal R).IsPrime := (isPrimeRing_iff_isPrime_bot (R := R)).mp inferInstance
  refine ⟨?_, ?_⟩
  · have hmul : annihilatorL J * J ≤ ⊥ := le_impL_iff.mp le_rfl
    rcases hp.le_or_le hmul with hL | hJle
    · exact le_bot_iff.mp hL
    · exact False.elim (hJ (le_bot_iff.mp hJle))
  · have hmul : J * annihilatorR J ≤ ⊥ := le_impR_iff.mp le_rfl
    rcases hp.le_or_le hmul with hJle | hR
    · exact False.elim (hJ (le_bot_iff.mp hJle))
    · exact le_bot_iff.mp hR

/-- Proposition 3.18 (`\label{prop4}`, repaired): if `P` is a prime two-sided ideal of a pseudo
BL-ring `R` such that every two-sided ideal `J ≥ P` is a double relative annihilator modulo `P`
(`impL (impR J P) P = J` or `impR (impL J P) P = J`), then `P` is a maximal two-sided ideal. -/
theorem IsPseudoBLRing.isMaximal_of_isPrime_of_forall_doubleAnnihilator
    (_h : IsPseudoBLRing R) {P : TwoSidedIdeal R} (hP : P.IsPrime)
    (hann : ∀ J : TwoSidedIdeal R, P ≤ J → impL (impR J P) P = J ∨ impR (impL J P) P = J) :
    P.IsMaximal := by
  refine ⟨⟨hP.ne_top, fun J hPJ ↦ ?_⟩⟩
  have hnot : ¬ J ≤ P := not_le_of_gt hPJ
  have himpR_le : impR J P ≤ P := by
    rcases hP.le_or_le (le_impR_iff.mp le_rfl : J * impR J P ≤ P) with h1 | h2
    · exact False.elim (hnot h1)
    · exact h2
  have himpL_le : impL J P ≤ P := by
    rcases hP.le_or_le (le_impL_iff.mp le_rfl : impL J P * J ≤ P) with h1 | h2
    · exact h1
    · exact False.elim (hnot h2)
  rcases hann J hPJ.le with hL | hR
  · rw [← hL, eq_top_iff]
    intro x _
    exact mem_impL_iff.mpr fun a ha ↦ P.mul_mem_left x a (himpR_le ha)
  · rw [← hR, eq_top_iff]
    intro x _
    exact mem_impR_iff.mpr fun a ha ↦ P.mul_mem_right a x (himpL_le ha)

/-- Helper for Proposition 3.19: if `I ⊔ annihilatorL I = ⊤` and `I ⊔ annihilatorR I = ⊤` in a ring
generated by idempotents, then `I ⊓ annihilatorL I = ⊥` and `I ⊓ annihilatorR I = ⊥`. -/
private lemma inf_annihilator_eq_bot_of_sup_eq_top (hgen : IsGeneratedByIdempotents R)
    {I : TwoSidedIdeal R} (hL : I ⊔ annihilatorL I = ⊤) (hR : I ⊔ annihilatorR I = ⊤) :
    I ⊓ annihilatorL I = ⊥ ∧ I ⊓ annihilatorR I = ⊥ := by
  refine ⟨eq_bot_iff.mpr fun z hz ↦ ?_, eq_bot_iff.mpr fun z hz ↦ ?_⟩
  · rcases (TwoSidedIdeal.mem_inf R).mp hz with ⟨hzI, hzL⟩
    obtain ⟨f, _, _, hzf⟩ := hgen z
    have hf : f ∈ I ⊔ annihilatorR I := hR ▸ TwoSidedIdeal.mem_top R
    rcases TwoSidedIdeal.mem_sup.mp hf with ⟨u, huI, v, hvR, rfl⟩
    rw [TwoSidedIdeal.mem_bot, ← hzf, mul_add,
      mem_annihilatorL_iff.mp hzL u huI, mem_annihilatorR_iff.mp hvR z hzI, add_zero]
  · rcases (TwoSidedIdeal.mem_inf R).mp hz with ⟨hzI, hzR⟩
    obtain ⟨f, _, hfz, _⟩ := hgen z
    have hf : f ∈ I ⊔ annihilatorL I := hL ▸ TwoSidedIdeal.mem_top R
    rcases TwoSidedIdeal.mem_sup.mp hf with ⟨u, huI, v, hvL, rfl⟩
    rw [TwoSidedIdeal.mem_bot, ← hfz, add_mul,
      mem_annihilatorR_iff.mp hzR u huI, mem_annihilatorL_iff.mp hvL z hzI, add_zero]

/-- Proposition 3.19 (`\label{prop5}`, repaired): if `R` is a pseudo BL-ring and `I` is a
two-sided ideal such that `I ⊔ annihilatorL I = ⊤` and `I ⊔ annihilatorR I = ⊤`, then
`I.toNonUnitalSubring` is a pseudo BL-ring. -/
theorem IsPseudoBLRing.toNonUnitalSubring_of_sup_annihilator_eq_top
    (h : IsPseudoBLRing R) {I : TwoSidedIdeal R}
    (hL : I ⊔ annihilatorL I = ⊤) (hR : I ⊔ annihilatorR I = ⊤) :
    IsPseudoBLRing I.toNonUnitalSubring := by
  obtain ⟨hdisjL, hdisjR⟩ := inf_annihilator_eq_bot_of_sup_eq_top h.isGeneratedByIdempotents hL hR
  have hgenI : IsGeneratedByIdempotents I.toNonUnitalSubring := by
    rintro ⟨x, hxI⟩
    obtain ⟨e, hee, hex, hxe⟩ := h.isGeneratedByIdempotents x
    have heL : e ∈ I ⊔ annihilatorL I := hL ▸ TwoSidedIdeal.mem_top R
    have heR : e ∈ I ⊔ annihilatorR I := hR ▸ TwoSidedIdeal.mem_top R
    rcases TwoSidedIdeal.mem_sup.mp heL with ⟨m₁, hm₁I, m₂, hm₂L, hm₁₂⟩
    rcases TwoSidedIdeal.mem_sup.mp heR with ⟨m₃, hm₃I, m₄, hm₄R, hm₃₄⟩
    have hm₁m₄ : m₁ * m₄ = 0 := (TwoSidedIdeal.mem_bot R).mp <|
      hdisjR ▸ (TwoSidedIdeal.mem_inf R).mpr ⟨I.mul_mem_right m₁ m₄ hm₁I,
        (annihilatorR I).mul_mem_left m₁ m₄ hm₄R⟩
    have hm₂m₃ : m₂ * m₃ = 0 := (TwoSidedIdeal.mem_bot R).mp <|
      hdisjL ▸ (TwoSidedIdeal.mem_inf R).mpr ⟨I.mul_mem_left m₂ m₃ hm₃I,
        (annihilatorL I).mul_mem_right m₂ m₃ hm₂L⟩
    have hm₁e : m₁ * e = m₁ := by
      have hdiff : m₁ - m₁ * e ∈ I ⊓ annihilatorL I :=
        (TwoSidedIdeal.mem_inf R).mpr ⟨I.sub_mem hm₁I (I.mul_mem_right m₁ e hm₁I), by
          have h1 : m₁ * e + m₂ * e = m₁ + m₂ := by rw [← add_mul, hm₁₂, hee]
          have hsub : m₁ - m₁ * e = m₂ * e - m₂ := by
            calc
              m₁ - m₁ * e = (m₁ + m₂) - m₂ - m₁ * e := by rw [add_sub_cancel_right]
              _ = (m₁ * e + m₂ * e) - m₂ - m₁ * e := by rw [h1]
              _ = m₂ * e - m₂ := by abel
          rw [hsub]
          exact (annihilatorL I).sub_mem ((annihilatorL I).mul_mem_right m₂ e hm₂L) hm₂L⟩
      exact (sub_eq_zero.mp ((TwoSidedIdeal.mem_bot R).mp (hdisjL ▸ hdiff))).symm
    have hm₁_eq : m₁ = m₁ * m₃ := by
      calc
        m₁ = m₁ * e := hm₁e.symm
        _ = m₁ * (m₃ + m₄) := by rw [← hm₃₄]
        _ = m₁ * m₃ + m₁ * m₄ := mul_add m₁ m₃ m₄
        _ = m₁ * m₃ := by rw [hm₁m₄, add_zero]
    have hem₃ : e * m₃ = m₃ := by
      have hdiff : m₃ - e * m₃ ∈ I ⊓ annihilatorR I :=
        (TwoSidedIdeal.mem_inf R).mpr ⟨I.sub_mem hm₃I (I.mul_mem_left e m₃ hm₃I), by
          have h1 : e * m₃ + e * m₄ = m₃ + m₄ := by rw [← mul_add, hm₃₄, hee]
          have hsub : m₃ - e * m₃ = e * m₄ - m₄ := by
            calc
              m₃ - e * m₃ = (m₃ + m₄) - m₄ - e * m₃ := by rw [add_sub_cancel_right]
              _ = (e * m₃ + e * m₄) - m₄ - e * m₃ := by rw [h1]
              _ = e * m₄ - m₄ := by abel
          rw [hsub]
          exact (annihilatorR I).sub_mem ((annihilatorR I).mul_mem_left e m₄ hm₄R) hm₄R⟩
      exact (sub_eq_zero.mp ((TwoSidedIdeal.mem_bot R).mp (hdisjR ▸ hdiff))).symm
    have hm₃_eq : m₃ = m₁ * m₃ := by
      calc
        m₃ = e * m₃ := hem₃.symm
        _ = (m₁ + m₂) * m₃ := by rw [← hm₁₂]
        _ = m₁ * m₃ + m₂ * m₃ := add_mul m₁ m₂ m₃
        _ = m₁ * m₃ := by rw [hm₂m₃, add_zero]
    have hm₁₃ : m₁ = m₃ := hm₁_eq.trans hm₃_eq.symm
    have hm₁m₂ : m₁ * m₂ = 0 := (TwoSidedIdeal.mem_bot R).mp <|
      hdisjL ▸ (TwoSidedIdeal.mem_inf R).mpr ⟨I.mul_mem_right m₁ m₂ hm₁I,
        (annihilatorL I).mul_mem_left m₁ m₂ hm₂L⟩
    have hm₁_idem : m₁ * m₁ = m₁ := by
      calc
        m₁ * m₁ = m₁ * m₁ + m₁ * m₂ := by rw [hm₁m₂, add_zero]
        _ = m₁ * (m₁ + m₂) := (mul_add m₁ m₁ m₂).symm
        _ = m₁ * e := by rw [hm₁₂]
        _ = m₁ := hm₁e
    have hxI' : x ∈ I := TwoSidedIdeal.mem_toNonUnitalSubring.mp hxI
    refine ⟨⟨m₁, TwoSidedIdeal.mem_toNonUnitalSubring.mpr hm₁I⟩,
      Subtype.ext hm₁_idem, Subtype.ext ?_, Subtype.ext ?_⟩
    · calc
        m₁ * x = (m₁ + m₂) * x := by rw [add_mul, mem_annihilatorL_iff.mp hm₂L x hxI', add_zero]
        _ = e * x := by rw [hm₁₂]
        _ = x := hex
    · calc
        x * m₁ = x * m₃ := by rw [hm₁₃]
        _ = x * (m₃ + m₄) := by rw [mul_add, mem_annihilatorR_iff.mp hm₄R x hxI', add_zero]
        _ = x * e := by rw [hm₃₄]
        _ = x := hxe
  let liftIdeal (K : TwoSidedIdeal I.toNonUnitalSubring) : TwoSidedIdeal R :=
    TwoSidedIdeal.mk'
      {r : R | ∃ hr : r ∈ I.toNonUnitalSubring, (⟨r, hr⟩ : I.toNonUnitalSubring) ∈ K}
      ⟨TwoSidedIdeal.mem_toNonUnitalSubring.mpr I.zero_mem, K.zero_mem⟩
      (fun ⟨h1, hk1⟩ ⟨h2, hk2⟩ ↦ ⟨TwoSidedIdeal.mem_toNonUnitalSubring.mpr
        (I.add_mem (TwoSidedIdeal.mem_toNonUnitalSubring.mp h1)
          (TwoSidedIdeal.mem_toNonUnitalSubring.mp h2)), K.add_mem hk1 hk2⟩)
      (fun ⟨h1, hk1⟩ ↦ ⟨TwoSidedIdeal.mem_toNonUnitalSubring.mpr
        (I.neg_mem (TwoSidedIdeal.mem_toNonUnitalSubring.mp h1)), K.neg_mem hk1⟩)
      (fun {a r} ⟨hrI, hrK⟩ ↦ by
        have hrI' : r ∈ I := TwoSidedIdeal.mem_toNonUnitalSubring.mp hrI
        refine ⟨TwoSidedIdeal.mem_toNonUnitalSubring.mpr (I.mul_mem_left a r hrI'), ?_⟩
        obtain ⟨f, _, hfr, _⟩ := hgenI ⟨r, hrI⟩
        have hfrR : (f : R) * r = r := congrArg Subtype.val hfr
        have hafr : a * (f : R) ∈ I.toNonUnitalSubring :=
          TwoSidedIdeal.mem_toNonUnitalSubring.mpr
            (I.mul_mem_left a f (TwoSidedIdeal.mem_toNonUnitalSubring.mp f.2))
        have heq : (⟨a * r, TwoSidedIdeal.mem_toNonUnitalSubring.mpr (I.mul_mem_left a r hrI')⟩ :
            I.toNonUnitalSubring) = ⟨a * (f : R), hafr⟩ * ⟨r, hrI⟩ := Subtype.ext (by
          simp only [MulMemClass.coe_mul]; rw [mul_assoc, hfrR])
        rw [heq]
        exact K.mul_mem_left _ _ hrK)
      (fun {r a} ⟨hrI, hrK⟩ ↦ by
        have hrI' : r ∈ I := TwoSidedIdeal.mem_toNonUnitalSubring.mp hrI
        refine ⟨TwoSidedIdeal.mem_toNonUnitalSubring.mpr (I.mul_mem_right r a hrI'), ?_⟩
        obtain ⟨f, _, _, hrf⟩ := hgenI ⟨r, hrI⟩
        have hrfR : r * (f : R) = r := congrArg Subtype.val hrf
        have hfra : (f : R) * a ∈ I.toNonUnitalSubring :=
          TwoSidedIdeal.mem_toNonUnitalSubring.mpr
            (I.mul_mem_right f a (TwoSidedIdeal.mem_toNonUnitalSubring.mp f.2))
        have heq : (⟨r * a, TwoSidedIdeal.mem_toNonUnitalSubring.mpr (I.mul_mem_right r a hrI')⟩ :
            I.toNonUnitalSubring) = ⟨r, hrI⟩ * ⟨(f : R) * a, hfra⟩ := Subtype.ext (by
          simp only [MulMemClass.coe_mul]; rw [← mul_assoc, hrfR])
        rw [heq]
        exact K.mul_mem_right _ _ hrK)
  have hmem_lift : ∀ (K : TwoSidedIdeal I.toNonUnitalSubring) (r : R),
      r ∈ liftIdeal K ↔ ∃ hr : r ∈ I.toNonUnitalSubring, (⟨r, hr⟩ : I.toNonUnitalSubring) ∈ K :=
    fun K r ↦ TwoSidedIdeal.mem_mk' _ _ _ _ _ _ r
  have hlift_le : ∀ K : TwoSidedIdeal I.toNonUnitalSubring, liftIdeal K ≤ I :=
    fun K r hr ↦ TwoSidedIdeal.mem_toNonUnitalSubring.mp ((hmem_lift K r).mp hr).1
  refine ⟨hgenI, ?_, ?_⟩
  · rw [satisfiesPBLR1_iff_isMultiplicationRing]
    intro K M hKM
    have hKM' : liftIdeal K ≤ liftIdeal M := fun r hr ↦ by
      obtain ⟨hrI, hrK⟩ := (hmem_lift K r).mp hr
      exact (hmem_lift M r).mpr ⟨hrI, hKM hrK⟩
    obtain ⟨T, T', hT, hT'⟩ :=
      (satisfiesPBLR1_iff_isMultiplicationRing.mp h.satisfiesPBLR1) _ _ hKM'
    let S := I.toNonUnitalSubring
    let comapS (J : TwoSidedIdeal R) : TwoSidedIdeal S := J.comap (NonUnitalSubringClass.subtype S)
    refine ⟨comapS T, comapS T', ?_, ?_⟩
    · ext ⟨x, hxI⟩
      have hxK : x ∈ liftIdeal K ↔ (⟨x, hxI⟩ : S) ∈ K :=
        ⟨fun h' ↦ ((hmem_lift K x).mp h').2, fun h' ↦ (hmem_lift K x).mpr ⟨hxI, h'⟩⟩
      rw [← hxK, hT]
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · suffices ∃ h : x ∈ S, (⟨x, h⟩ : S) ∈ M * comapS T from this.2
        refine TwoSidedIdeal.mul_induction_on
          (p := fun y ↦ ∃ hy : y ∈ S, (⟨y, hy⟩ : S) ∈ M * comapS T) hx
          (fun m hm t ht ↦ ?_)
          ⟨S.zero_mem, (M * comapS T).zero_mem⟩
          (fun _ _ ⟨ha, haM⟩ ⟨hb, hbM⟩ ↦ ⟨S.add_mem ha hb, (M * comapS T).add_mem haM hbM⟩)
          (fun _ ⟨ha, haM⟩ ↦ ⟨S.neg_mem ha, (M * comapS T).neg_mem haM⟩)
        obtain ⟨hmI, hmM⟩ := (hmem_lift M m).mp hm
        obtain ⟨f, _, _, hmf⟩ := hgenI ⟨m, hmI⟩
        have hmfR : m * (f : R) = m := congrArg Subtype.val hmf
        have hft : (f : R) * t ∈ S := TwoSidedIdeal.mem_toNonUnitalSubring.mpr
          (I.mul_mem_right f t (TwoSidedIdeal.mem_toNonUnitalSubring.mp f.2))
        have hftT : (⟨(f : R) * t, hft⟩ : S) ∈ comapS T := T.mul_mem_left f t ht
        have hmt : m * t ∈ S := TwoSidedIdeal.mem_toNonUnitalSubring.mpr
          (I.mul_mem_right m t (hlift_le M hm))
        have heq : (⟨m * t, hmt⟩ : S) = ⟨m, hmI⟩ * ⟨(f : R) * t, hft⟩ := Subtype.ext (by
          simp only [MulMemClass.coe_mul]
          rw [← mul_assoc, hmfR])
        exact ⟨hmt, heq ▸ TwoSidedIdeal.mul_mem_mul hmM hftT⟩
      · refine TwoSidedIdeal.mul_induction_on (p := fun y : S ↦ (y : R) ∈ liftIdeal M * T) hx
          (fun m hm t ht ↦ TwoSidedIdeal.mul_mem_mul ((hmem_lift M m.1).mpr ⟨m.2, hm⟩) ht)
          (liftIdeal M * T).zero_mem
          (fun _ _ h1 h2 ↦ (liftIdeal M * T).add_mem h1 h2)
          (fun _ h1 ↦ (liftIdeal M * T).neg_mem h1)
    · ext ⟨x, hxI⟩
      have hxK : x ∈ liftIdeal K ↔ (⟨x, hxI⟩ : S) ∈ K :=
        ⟨fun h' ↦ ((hmem_lift K x).mp h').2, fun h' ↦ (hmem_lift K x).mpr ⟨hxI, h'⟩⟩
      rw [← hxK, hT']
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · suffices ∃ h : x ∈ S, (⟨x, h⟩ : S) ∈ comapS T' * M from this.2
        refine TwoSidedIdeal.mul_induction_on
          (p := fun y ↦ ∃ hy : y ∈ S, (⟨y, hy⟩ : S) ∈ comapS T' * M) hx
          (fun t ht m hm ↦ ?_)
          ⟨S.zero_mem, (comapS T' * M).zero_mem⟩
          (fun _ _ ⟨ha, haM⟩ ⟨hb, hbM⟩ ↦ ⟨S.add_mem ha hb, (comapS T' * M).add_mem haM hbM⟩)
          (fun _ ⟨ha, haM⟩ ↦ ⟨S.neg_mem ha, (comapS T' * M).neg_mem haM⟩)
        obtain ⟨hmI, hmM⟩ := (hmem_lift M m).mp hm
        obtain ⟨f, _, hmf, _⟩ := hgenI ⟨m, hmI⟩
        have hmfR : (f : R) * m = m := congrArg Subtype.val hmf
        have htf : t * (f : R) ∈ S := TwoSidedIdeal.mem_toNonUnitalSubring.mpr
          (I.mul_mem_left t f (TwoSidedIdeal.mem_toNonUnitalSubring.mp f.2))
        have htfT : (⟨t * (f : R), htf⟩ : S) ∈ comapS T' := T'.mul_mem_right t f ht
        have htm : t * m ∈ S := TwoSidedIdeal.mem_toNonUnitalSubring.mpr
          (I.mul_mem_left t m (hlift_le M hm))
        have heq : (⟨t * m, htm⟩ : S) = ⟨t * (f : R), htf⟩ * ⟨m, hmI⟩ := Subtype.ext (by
          simp only [MulMemClass.coe_mul]
          rw [mul_assoc, hmfR])
        exact ⟨htm, heq ▸ TwoSidedIdeal.mul_mem_mul htfT hmM⟩
      · refine TwoSidedIdeal.mul_induction_on (p := fun y : S ↦ (y : R) ∈ T' * liftIdeal M) hx
          (fun t ht m hm ↦ TwoSidedIdeal.mul_mem_mul ht ((hmem_lift M m.1).mpr ⟨m.2, hm⟩))
          (T' * liftIdeal M).zero_mem
          (fun _ _ h1 h2 ↦ (T' * liftIdeal M).add_mem h1 h2)
          (fun _ h1 ↦ (T' * liftIdeal M).neg_mem h1)
  · intro K M
    refine ⟨eq_top_iff.mpr fun ⟨x, hxI⟩ _ ↦ ?_, eq_top_iff.mpr fun ⟨x, hxI⟩ _ ↦ ?_⟩
    · obtain ⟨e, _, _, hxe⟩ := hgenI ⟨x, hxI⟩
      have heR : (e : R) ∈ impL (liftIdeal K) (liftIdeal M) ⊔ impL (liftIdeal M) (liftIdeal K) :=
        (h.satisfiesPBLR2 _ _).1 ▸ TwoSidedIdeal.mem_top R
      rcases TwoSidedIdeal.mem_sup.mp heR with ⟨u, hu, v, hv, huv⟩
      have hxI' : x ∈ I := TwoSidedIdeal.mem_toNonUnitalSubring.mp hxI
      have hxu : x * u ∈ I.toNonUnitalSubring :=
        TwoSidedIdeal.mem_toNonUnitalSubring.mpr (I.mul_mem_right x u hxI')
      have hxv : x * v ∈ I.toNonUnitalSubring :=
        TwoSidedIdeal.mem_toNonUnitalSubring.mpr (I.mul_mem_right x v hxI')
      have hxeR : x * (e : R) = x := congrArg Subtype.val hxe
      have hsplit : (⟨x, hxI⟩ : I.toNonUnitalSubring) = ⟨x * u, hxu⟩ + ⟨x * v, hxv⟩ := by
        apply Subtype.ext
        simp only [AddMemClass.coe_add]
        rw [← mul_add, huv, hxeR]
      rw [hsplit]
      refine TwoSidedIdeal.add_mem _ (TwoSidedIdeal.mem_sup_left ?_)
        (TwoSidedIdeal.mem_sup_right ?_)
      · refine mem_impL_iff.mpr fun ⟨a, haI⟩ haK ↦ ?_
        have hxa : (x * u) * a ∈ liftIdeal M :=
          mem_impL_iff.mp ((impL (liftIdeal K) (liftIdeal M)).mul_mem_left x u hu) a
            ((hmem_lift K a).mpr ⟨haI, haK⟩)
        exact ((hmem_lift M ((x * u) * a)).mp hxa).2
      · refine mem_impL_iff.mpr fun ⟨a, haI⟩ haM ↦ ?_
        have hxa : (x * v) * a ∈ liftIdeal K :=
          mem_impL_iff.mp ((impL (liftIdeal M) (liftIdeal K)).mul_mem_left x v hv) a
            ((hmem_lift M a).mpr ⟨haI, haM⟩)
        exact ((hmem_lift K ((x * v) * a)).mp hxa).2
    · obtain ⟨e, _, hex, _⟩ := hgenI ⟨x, hxI⟩
      have heR : (e : R) ∈ impR (liftIdeal K) (liftIdeal M) ⊔ impR (liftIdeal M) (liftIdeal K) :=
        (h.satisfiesPBLR2 _ _).2 ▸ TwoSidedIdeal.mem_top R
      rcases TwoSidedIdeal.mem_sup.mp heR with ⟨u, hu, v, hv, huv⟩
      have hxI' : x ∈ I := TwoSidedIdeal.mem_toNonUnitalSubring.mp hxI
      have hux : u * x ∈ I.toNonUnitalSubring :=
        TwoSidedIdeal.mem_toNonUnitalSubring.mpr (I.mul_mem_left u x hxI')
      have hvx : v * x ∈ I.toNonUnitalSubring :=
        TwoSidedIdeal.mem_toNonUnitalSubring.mpr (I.mul_mem_left v x hxI')
      have hexR : (e : R) * x = x := congrArg Subtype.val hex
      have hsplit : (⟨x, hxI⟩ : I.toNonUnitalSubring) = ⟨u * x, hux⟩ + ⟨v * x, hvx⟩ := by
        apply Subtype.ext
        simp only [AddMemClass.coe_add]
        rw [← add_mul, huv, hexR]
      rw [hsplit]
      refine TwoSidedIdeal.add_mem _ (TwoSidedIdeal.mem_sup_left ?_)
        (TwoSidedIdeal.mem_sup_right ?_)
      · refine mem_impR_iff.mpr fun ⟨a, haI⟩ haK ↦ ?_
        have hax : a * (u * x) ∈ liftIdeal M :=
          mem_impR_iff.mp ((impR (liftIdeal K) (liftIdeal M)).mul_mem_right u x hu) a
            ((hmem_lift K a).mpr ⟨haI, haK⟩)
        exact ((hmem_lift M (a * (u * x))).mp hax).2
      · refine mem_impR_iff.mpr fun ⟨a, haI⟩ haM ↦ ?_
        have hax : a * (v * x) ∈ liftIdeal K :=
          mem_impR_iff.mp ((impR (liftIdeal M) (liftIdeal K)).mul_mem_right v x hv) a
            ((hmem_lift M a).mpr ⟨haI, haM⟩)
        exact ((hmem_lift K (a * (v * x))).mp hax).2

end PrimeAndIdealSubrings

section ClosureOperations

/-- The external direct sum `⨁ i, R i` realized as the `NonUnitalSubring` of finitely supported
elements in the direct product `∀ i, R i`. -/
def directSumSubring {ι : Type*} (R : ι → Type*) [∀ i, NonUnitalRing (R i)] :
    NonUnitalSubring (∀ i, R i) where
  carrier := {f | Set.Finite {i | f i ≠ 0}}
  zero_mem' := by simp
  add_mem' {f g} hf hg := (hf.union hg).subset fun i hi ↦ by
    simp only [Pi.add_apply, ne_eq] at hi
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_contra h
    push Not at h
    exact hi (by rw [h.1, h.2, add_zero])
  neg_mem' {f} hf := by simpa using hf
  mul_mem' {f g} hf _ := hf.subset fun i hi ↦ by
    simp only [Pi.mul_apply, ne_eq] at hi
    simp only [Set.mem_ofPred_eq]
    intro h0
    exact hi (by rw [h0, zero_mul])

/-- Proposition 3.20(1) (`\label{prop3'}`): any finite direct product of pseudo BL-rings is a
pseudo BL-ring. -/
theorem IsPseudoBLRing.pi {ι : Type*} [Finite ι] (R : ι → Type*) [∀ i, NonUnitalRing (R i)]
    (h : ∀ i, IsPseudoBLRing (R i)) : IsPseudoBLRing (∀ i, R i) := by
  classical
  cases nonempty_fintype ι
  let upd (i : ι) (a : R i) : ∀ j, R j := Function.update (0 : ∀ j, R j) i a
  have hupd_zero : ∀ i : ι, upd i 0 = 0 := fun i ↦ by
    ext j; simp [upd]
  have hupd_add : ∀ (i : ι) (a b : R i), upd i (a + b) = upd i a + upd i b := fun i a b ↦ by
    ext j; by_cases hij : j = i
    · subst hij; simp [upd]
    · simp [upd, hij]
  have hupd_neg : ∀ (i : ι) (a : R i), upd i (-a) = -upd i a := fun i a ↦ by
    ext j; by_cases hij : j = i
    · subst hij; simp [upd]
    · simp [upd, hij]
  have hupd_mul : ∀ (i : ι) (a b : R i), upd i (a * b) = upd i a * upd i b := fun i a b ↦ by
    ext j; by_cases hij : j = i
    · subst hij; simp [upd]
    · simp [upd, hij]
  have hsum_upd : ∀ x : ∀ i, R i, x = ∑ i : ι, upd i (x i) := fun x ↦ by
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [upd]
    · intro k _ hkj; simp [upd, hkj.symm]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have hgen : IsGeneratedByIdempotents (∀ i, R i) := by
    intro x
    choose e he using fun i ↦ (h i).isGeneratedByIdempotents (x i)
    exact ⟨e, funext fun i ↦ (he i).1, funext fun i ↦ (he i).2.1, funext fun i ↦ (he i).2.2⟩
  let proj (I : TwoSidedIdeal (∀ i, R i)) (i : ι) : TwoSidedIdeal (R i) :=
    TwoSidedIdeal.mk' {a : R i | upd i a ∈ I}
      (by change upd i 0 ∈ I; rw [hupd_zero]; exact I.zero_mem)
      (fun ha hb ↦ by change upd i (_ + _) ∈ I; rw [hupd_add]; exact I.add_mem ha hb)
      (fun ha ↦ by change upd i (-_) ∈ I; rw [hupd_neg]; exact I.neg_mem ha)
      (fun {r a} ha ↦ by change upd i (r * a) ∈ I; rw [hupd_mul]; exact I.mul_mem_left _ _ ha)
      (fun {a r} ha ↦ by change upd i (a * r) ∈ I; rw [hupd_mul]; exact I.mul_mem_right _ _ ha)
  have hmem_mk : ∀ (I : TwoSidedIdeal (∀ i, R i)) (i : ι) (a : R i),
      a ∈ proj I i ↔ upd i a ∈ I :=
    fun I i a ↦ TwoSidedIdeal.mem_mk' _ _ _ _ _ _ a
  have hmem_proj : ∀ (I : TwoSidedIdeal (∀ i, R i)) (x : ∀ i, R i),
      x ∈ I ↔ ∀ i, x i ∈ proj I i := by
    intro I x
    refine ⟨fun hx i ↦ ?_, fun hx ↦ ?_⟩
    · rw [hmem_mk]
      obtain ⟨e, _, hex, _⟩ := (h i).isGeneratedByIdempotents (x i)
      have heq : upd i (x i) = upd i e * x := by
        ext j; by_cases hij : j = i
        · subst hij; simp [upd, hex]
        · simp [upd, hij]
      rw [heq]
      exact I.mul_mem_left _ _ hx
    · rw [hsum_upd x]
      exact Finset.sum_induction _ (· ∈ I) (fun _ _ ↦ I.add_mem) I.zero_mem fun i _ ↦
        (hmem_mk I i (x i)).mp (hx i)
  have hmem_impL_proj : ∀ (I J : TwoSidedIdeal (∀ i, R i)) (i : ι) (a : R i),
      a ∈ proj (impL I J) i ↔ a ∈ impL (proj I i) (proj J i) := by
    intro I J i a
    rw [hmem_mk, mem_impL_iff, mem_impL_iff]
    refine ⟨fun ha b hb ↦ ?_, fun ha x hx ↦ ?_⟩
    · rw [hmem_mk, hupd_mul]
      exact ha _ ((hmem_mk I i b).mp hb)
    · rw [hmem_proj]
      intro j
      by_cases hij : j = i
      · subst hij
        simpa [upd] using ha (x j) ((hmem_proj I x).mp hx j)
      · simp [upd, hij, (proj J j).zero_mem]
  have hmem_impR_proj : ∀ (I J : TwoSidedIdeal (∀ i, R i)) (i : ι) (a : R i),
      a ∈ proj (impR I J) i ↔ a ∈ impR (proj I i) (proj J i) := by
    intro I J i a
    rw [hmem_mk, mem_impR_iff, mem_impR_iff]
    refine ⟨fun ha b hb ↦ ?_, fun ha x hx ↦ ?_⟩
    · rw [hmem_mk, hupd_mul]
      exact ha _ ((hmem_mk I i b).mp hb)
    · rw [hmem_proj]
      intro j
      by_cases hij : j = i
      · subst hij
        simpa [upd] using ha (x j) ((hmem_proj I x).mp hx j)
      · simp [upd, hij, (proj J j).zero_mem]
  refine ⟨hgen, ?_, ?_⟩
  · rw [satisfiesPBLR1_iff_isMultiplicationRing]
    intro I J hIJ
    have hproj : ∀ i, proj I i ≤ proj J i := fun i a ha ↦
      (hmem_mk J i a).mpr (hIJ ((hmem_mk I i a).mp ha))
    choose K K' hK using fun i ↦
      (satisfiesPBLR1_iff_isMultiplicationRing.mp (h i).satisfiesPBLR1) _ _ (hproj i)
    let lift (L : ∀ i, TwoSidedIdeal (R i)) : TwoSidedIdeal (∀ i, R i) :=
      TwoSidedIdeal.mk' {x : ∀ i, R i | ∀ i, x i ∈ L i}
        (fun i ↦ (L i).zero_mem)
        (fun hx hy i ↦ (L i).add_mem (hx i) (hy i))
        (fun hx i ↦ (L i).neg_mem (hx i))
        (fun {r x} hx i ↦ (L i).mul_mem_left (r i) (x i) (hx i))
        (fun {x r} hx i ↦ (L i).mul_mem_right (x i) (r i) (hx i))
    have hmem_lift : ∀ (L : ∀ i, TwoSidedIdeal (R i)) (x : ∀ i, R i),
        x ∈ lift L ↔ ∀ i, x i ∈ L i :=
      fun L x ↦ TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x
    refine ⟨lift K, lift K', ?_, ?_⟩
    · ext x
      rw [hmem_proj]
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · rw [hsum_upd x]
        refine Finset.sum_induction _ (· ∈ J * lift K) (fun _ _ ↦ (J * lift K).add_mem)
          (J * lift K).zero_mem fun i _ ↦ ?_
        have hxi : x i ∈ proj J i * K i := (hK i).1 ▸ hx i
        refine TwoSidedIdeal.mul_induction_on (p := fun c ↦ upd i c ∈ J * lift K) hxi
          (fun a ha b hb ↦ ?_) (by rw [hupd_zero]; exact (J * lift K).zero_mem)
          (fun _ _ hu hv ↦ by rw [hupd_add]; exact (J * lift K).add_mem hu hv)
          (fun _ hu ↦ by rw [hupd_neg]; exact (J * lift K).neg_mem hu)
        rw [hupd_mul]
        refine TwoSidedIdeal.mul_mem_mul ((hmem_mk J i a).mp ha) ?_
        rw [hmem_lift]
        intro j; by_cases hij : j = i
        · subst hij; simpa [upd] using hb
        · simp [upd, hij, (K j).zero_mem]
      · refine TwoSidedIdeal.mul_induction_on (p := fun c ↦ ∀ i, c i ∈ proj I i) hx
          (fun a ha b hb i ↦ ?_) (fun i ↦ (proj I i).zero_mem)
          (fun _ _ hu hv i ↦ (proj I i).add_mem (hu i) (hv i))
          (fun _ hu i ↦ (proj I i).neg_mem (hu i))
        rw [(hK i).1]
        exact TwoSidedIdeal.mul_mem_mul ((hmem_proj J a).mp ha i) ((hmem_lift K b).mp hb i)
    · ext x
      rw [hmem_proj]
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · rw [hsum_upd x]
        refine Finset.sum_induction _ (· ∈ lift K' * J) (fun _ _ ↦ (lift K' * J).add_mem)
          (lift K' * J).zero_mem fun i _ ↦ ?_
        have hxi : x i ∈ K' i * proj J i := (hK i).2 ▸ hx i
        refine TwoSidedIdeal.mul_induction_on (p := fun c ↦ upd i c ∈ lift K' * J) hxi
          (fun a ha b hb ↦ ?_) (by rw [hupd_zero]; exact (lift K' * J).zero_mem)
          (fun _ _ hu hv ↦ by rw [hupd_add]; exact (lift K' * J).add_mem hu hv)
          (fun _ hu ↦ by rw [hupd_neg]; exact (lift K' * J).neg_mem hu)
        rw [hupd_mul]
        refine TwoSidedIdeal.mul_mem_mul ?_ ((hmem_mk J i b).mp hb)
        rw [hmem_lift]
        intro j; by_cases hij : j = i
        · subst hij; simpa [upd] using ha
        · simp [upd, hij, (K' j).zero_mem]
      · refine TwoSidedIdeal.mul_induction_on (p := fun c ↦ ∀ i, c i ∈ proj I i) hx
          (fun a ha b hb i ↦ ?_) (fun i ↦ (proj I i).zero_mem)
          (fun _ _ hu hv i ↦ (proj I i).add_mem (hu i) (hv i))
          (fun _ hu i ↦ (proj I i).neg_mem (hu i))
        rw [(hK i).2]
        exact TwoSidedIdeal.mul_mem_mul ((hmem_lift K' a).mp ha i) ((hmem_proj J b).mp hb i)
  · intro I J
    refine ⟨eq_top_iff.mpr fun x _ ↦ ?_, eq_top_iff.mpr fun x _ ↦ ?_⟩
    · rw [hsum_upd x]
      refine Finset.sum_induction _ (· ∈ impL I J ⊔ impL J I)
        (fun _ _ ↦ (impL I J ⊔ impL J I).add_mem) (impL I J ⊔ impL J I).zero_mem fun i _ ↦ ?_
      have hxi : x i ∈ impL (proj I i) (proj J i) ⊔ impL (proj J i) (proj I i) :=
        ((h i).satisfiesPBLR2 _ _).1 ▸ TwoSidedIdeal.mem_top (R i)
      rcases TwoSidedIdeal.mem_sup.mp hxi with ⟨u, hu, v, hv, huv⟩
      rw [← huv, hupd_add]
      refine TwoSidedIdeal.add_mem _ (TwoSidedIdeal.mem_sup_left ?_)
        (TwoSidedIdeal.mem_sup_right ?_)
      · exact (hmem_mk (impL I J) i u).mp ((hmem_impL_proj I J i u).mpr hu)
      · exact (hmem_mk (impL J I) i v).mp ((hmem_impL_proj J I i v).mpr hv)
    · rw [hsum_upd x]
      refine Finset.sum_induction _ (· ∈ impR I J ⊔ impR J I)
        (fun _ _ ↦ (impR I J ⊔ impR J I).add_mem) (impR I J ⊔ impR J I).zero_mem fun i _ ↦ ?_
      have hxi : x i ∈ impR (proj I i) (proj J i) ⊔ impR (proj J i) (proj I i) :=
        ((h i).satisfiesPBLR2 _ _).2 ▸ TwoSidedIdeal.mem_top (R i)
      rcases TwoSidedIdeal.mem_sup.mp hxi with ⟨u, hu, v, hv, huv⟩
      rw [← huv, hupd_add]
      refine TwoSidedIdeal.add_mem _ (TwoSidedIdeal.mem_sup_left ?_)
        (TwoSidedIdeal.mem_sup_right ?_)
      · exact (hmem_mk (impR I J) i u).mp ((hmem_impR_proj I J i u).mpr hu)
      · exact (hmem_mk (impR J I) i v).mp ((hmem_impR_proj J I i v).mpr hv)

/-- Proposition 3.20(2) (`\label{prop3'}`): any arbitrary direct sum `directSumSubring R` of
pseudo BL-rings is a pseudo BL-ring. -/
theorem IsPseudoBLRing.directSum {ι : Type*} (R : ι → Type*) [∀ i, NonUnitalRing (R i)]
    (h : ∀ i, IsPseudoBLRing (R i)) : IsPseudoBLRing (directSumSubring R) := by
  classical
  let single (i : ι) (a : R i) : directSumSubring R :=
    ⟨Function.update (0 : ∀ j, R j) i a, (Set.finite_singleton i).subset fun j hj ↦ by
      by_contra hji; simp [Set.mem_singleton_iff.not.mp hji] at hj⟩
  have hsingle_zero : ∀ i : ι, single i 0 = 0 := fun i ↦ by
    apply Subtype.ext; ext j; by_cases hij : j = i <;> simp [single, hij]
  have hsingle_add : ∀ (i : ι) (a b : R i), single i (a + b) = single i a + single i b :=
    fun i a b ↦ by
      apply Subtype.ext; ext j; by_cases hij : j = i
      · subst hij; simp [single]
      · simp [single, hij]
  have hsingle_neg : ∀ (i : ι) (a : R i), single i (-a) = -single i a := fun i a ↦ by
    apply Subtype.ext; ext j; by_cases hij : j = i
    · subst hij; simp [single]
    · simp [single, hij]
  have hsingle_mul : ∀ (i : ι) (a b : R i), single i (a * b) = single i a * single i b :=
    fun i a b ↦ by
      apply Subtype.ext; ext j; by_cases hij : j = i
      · subst hij; simp [single]
      · simp [single, hij]
  have hcoe_finset_sum : ∀ (s : Finset ι) (f : ι → directSumSubring R) (j : ι),
      (∑ i ∈ s, f i).1 j = ∑ i ∈ s, (f i).1 j := by
    intro s f j
    refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    simp only [AddMemClass.coe_add, Pi.add_apply, ih]
  have hsupp : ∀ x : directSumSubring R, Set.Finite {i : ι | x.1 i ≠ 0} := fun x ↦ x.2
  have hsum_supp : ∀ x : directSumSubring R,
      x = ∑ i ∈ (hsupp x).toFinset, single i (x.1 i) := by
    intro x
    apply Subtype.ext
    ext j
    rw [hcoe_finset_sum]
    by_cases hj : j ∈ (hsupp x).toFinset
    · rw [Finset.sum_eq_single j]
      · simp [single]
      · intro k _ hkj; simp [single, hkj.symm]
      · intro hnj; exact False.elim (hnj hj)
    · rw [Finset.sum_eq_zero]
      · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hj
        exact hj
      · intro k hk
        have hkj : j ≠ k := fun hjk ↦ hj (hjk ▸ hk)
        simp [single, hkj]
  have hgen : IsGeneratedByIdempotents (directSumSubring R) := by
    intro x
    let s := (hsupp x).toFinset
    choose e he using fun i : ι ↦ (h i).isGeneratedByIdempotents (x.1 i)
    refine ⟨∑ i ∈ s, single i (e i), ?_, ?_, ?_⟩
    · apply Subtype.ext; ext j
      change (∑ i ∈ s, single i (e i)).1 j * (∑ i ∈ s, single i (e i)).1 j =
        (∑ i ∈ s, single i (e i)).1 j
      rw [hcoe_finset_sum]
      by_cases hj : j ∈ s
      · rw [Finset.sum_eq_single j]
        · simp [single, (he j).1]
        · intro k _ hkj; simp [single, hkj.symm]
        · intro hnj; exact False.elim (hnj hj)
      · rw [Finset.sum_eq_zero]
        · simp
        · intro k hk; simp [single, show j ≠ k from fun hjk ↦ hj (hjk ▸ hk)]
    · apply Subtype.ext; ext j
      change (∑ i ∈ s, single i (e i)).1 j * x.1 j = x.1 j
      rw [hcoe_finset_sum]
      by_cases hj : j ∈ s
      · rw [Finset.sum_eq_single j]
        · simp [single, (he j).2.1]
        · intro k _ hkj; simp [single, hkj.symm]
        · intro hnj; exact False.elim (hnj hj)
      · rw [Finset.sum_eq_zero]
        · simp only [s, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hj
          simp [hj]
        · intro k hk; simp [single, show j ≠ k from fun hjk ↦ hj (hjk ▸ hk)]
    · apply Subtype.ext; ext j
      change x.1 j * (∑ i ∈ s, single i (e i)).1 j = x.1 j
      rw [hcoe_finset_sum]
      by_cases hj : j ∈ s
      · rw [Finset.sum_eq_single j]
        · simp [single, (he j).2.2]
        · intro k _ hkj; simp [single, hkj.symm]
        · intro hnj; exact False.elim (hnj hj)
      · rw [Finset.sum_eq_zero]
        · simp only [s, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hj
          simp [hj]
        · intro k hk; simp [single, show j ≠ k from fun hjk ↦ hj (hjk ▸ hk)]
  let proj (I : TwoSidedIdeal (directSumSubring R)) (i : ι) : TwoSidedIdeal (R i) :=
    TwoSidedIdeal.mk' {a : R i | single i a ∈ I}
      (by change single i 0 ∈ I; rw [hsingle_zero]; exact I.zero_mem)
      (fun ha hb ↦ by change single i (_ + _) ∈ I; rw [hsingle_add]; exact I.add_mem ha hb)
      (fun ha ↦ by change single i (-_) ∈ I; rw [hsingle_neg]; exact I.neg_mem ha)
      (fun {r a} ha ↦ by
        change single i (r * a) ∈ I; rw [hsingle_mul]; exact I.mul_mem_left _ _ ha)
      (fun {a r} ha ↦ by
        change single i (a * r) ∈ I; rw [hsingle_mul]; exact I.mul_mem_right _ _ ha)
  have hmem_mk : ∀ (I : TwoSidedIdeal (directSumSubring R)) (i : ι) (a : R i),
      a ∈ proj I i ↔ single i a ∈ I :=
    fun I i a ↦ TwoSidedIdeal.mem_mk' _ _ _ _ _ _ a
  have hmem_proj : ∀ (I : TwoSidedIdeal (directSumSubring R)) (x : directSumSubring R),
      x ∈ I ↔ ∀ i, x.1 i ∈ proj I i := by
    intro I x
    refine ⟨fun hx i ↦ ?_, fun hx ↦ ?_⟩
    · rw [hmem_mk]
      obtain ⟨e, _, hex, _⟩ := (h i).isGeneratedByIdempotents (x.1 i)
      have heq : single i (x.1 i) = single i e * x := by
        apply Subtype.ext; ext j; by_cases hij : j = i
        · subst hij; simp [single, hex]
        · simp [single, hij]
      rw [heq]
      exact I.mul_mem_left _ _ hx
    · rw [hsum_supp x]
      exact Finset.sum_induction _ (· ∈ I) (fun _ _ ↦ I.add_mem) I.zero_mem fun i _ ↦
        (hmem_mk I i (x.1 i)).mp (hx i)
  have hmem_impL_proj : ∀ (I J : TwoSidedIdeal (directSumSubring R)) (i : ι) (a : R i),
      a ∈ proj (impL I J) i ↔ a ∈ impL (proj I i) (proj J i) := by
    intro I J i a
    rw [hmem_mk, mem_impL_iff, mem_impL_iff]
    refine ⟨fun ha b hb ↦ ?_, fun ha x hx ↦ ?_⟩
    · rw [hmem_mk, hsingle_mul]
      exact ha _ ((hmem_mk I i b).mp hb)
    · rw [hmem_proj]
      intro j
      by_cases hij : j = i
      · subst hij
        simpa [single] using ha (x.1 j) ((hmem_proj I x).mp hx j)
      · simp [single, hij, (proj J j).zero_mem]
  have hmem_impR_proj : ∀ (I J : TwoSidedIdeal (directSumSubring R)) (i : ι) (a : R i),
      a ∈ proj (impR I J) i ↔ a ∈ impR (proj I i) (proj J i) := by
    intro I J i a
    rw [hmem_mk, mem_impR_iff, mem_impR_iff]
    refine ⟨fun ha b hb ↦ ?_, fun ha x hx ↦ ?_⟩
    · rw [hmem_mk, hsingle_mul]
      exact ha _ ((hmem_mk I i b).mp hb)
    · rw [hmem_proj]
      intro j
      by_cases hij : j = i
      · subst hij
        simpa [single] using ha (x.1 j) ((hmem_proj I x).mp hx j)
      · simp [single, hij, (proj J j).zero_mem]
  refine ⟨hgen, ?_, ?_⟩
  · rw [satisfiesPBLR1_iff_isMultiplicationRing]
    intro I J hIJ
    have hproj : ∀ i, proj I i ≤ proj J i := fun i a ha ↦
      (hmem_mk J i a).mpr (hIJ ((hmem_mk I i a).mp ha))
    choose K K' hK using fun i ↦
      (satisfiesPBLR1_iff_isMultiplicationRing.mp (h i).satisfiesPBLR1) _ _ (hproj i)
    let lift (L : ∀ i, TwoSidedIdeal (R i)) : TwoSidedIdeal (directSumSubring R) :=
      TwoSidedIdeal.mk' {x : directSumSubring R | ∀ i, x.1 i ∈ L i}
        (fun i ↦ (L i).zero_mem)
        (fun hx hy i ↦ (L i).add_mem (hx i) (hy i))
        (fun hx i ↦ (L i).neg_mem (hx i))
        (fun {r x} hx i ↦ (L i).mul_mem_left (r.1 i) (x.1 i) (hx i))
        (fun {x r} hx i ↦ (L i).mul_mem_right (x.1 i) (r.1 i) (hx i))
    have hmem_lift : ∀ (L : ∀ i, TwoSidedIdeal (R i)) (x : directSumSubring R),
        x ∈ lift L ↔ ∀ i, x.1 i ∈ L i :=
      fun L x ↦ TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x
    refine ⟨lift K, lift K', ?_, ?_⟩
    · ext x
      rw [hmem_proj]
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · rw [hsum_supp x]
        refine Finset.sum_induction _ (· ∈ J * lift K) (fun _ _ ↦ (J * lift K).add_mem)
          (J * lift K).zero_mem fun i _ ↦ ?_
        have hxi : x.1 i ∈ proj J i * K i := (hK i).1 ▸ hx i
        refine TwoSidedIdeal.mul_induction_on (p := fun c ↦ single i c ∈ J * lift K) hxi
          (fun a ha b hb ↦ ?_) (by rw [hsingle_zero]; exact (J * lift K).zero_mem)
          (fun _ _ hu hv ↦ by rw [hsingle_add]; exact (J * lift K).add_mem hu hv)
          (fun _ hu ↦ by rw [hsingle_neg]; exact (J * lift K).neg_mem hu)
        rw [hsingle_mul]
        refine TwoSidedIdeal.mul_mem_mul ((hmem_mk J i a).mp ha) ?_
        rw [hmem_lift]
        intro j; by_cases hij : j = i
        · subst hij; simpa [single] using hb
        · simp [single, hij, (K j).zero_mem]
      · refine TwoSidedIdeal.mul_induction_on (p := fun c ↦ ∀ i, c.1 i ∈ proj I i) hx
          (fun a ha b hb i ↦ ?_) (fun i ↦ (proj I i).zero_mem)
          (fun _ _ hu hv i ↦ (proj I i).add_mem (hu i) (hv i))
          (fun _ hu i ↦ (proj I i).neg_mem (hu i))
        rw [(hK i).1]
        exact TwoSidedIdeal.mul_mem_mul ((hmem_proj J a).mp ha i) ((hmem_lift K b).mp hb i)
    · ext x
      rw [hmem_proj]
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · rw [hsum_supp x]
        refine Finset.sum_induction _ (· ∈ lift K' * J) (fun _ _ ↦ (lift K' * J).add_mem)
          (lift K' * J).zero_mem fun i _ ↦ ?_
        have hxi : x.1 i ∈ K' i * proj J i := (hK i).2 ▸ hx i
        refine TwoSidedIdeal.mul_induction_on (p := fun c ↦ single i c ∈ lift K' * J) hxi
          (fun a ha b hb ↦ ?_) (by rw [hsingle_zero]; exact (lift K' * J).zero_mem)
          (fun _ _ hu hv ↦ by rw [hsingle_add]; exact (lift K' * J).add_mem hu hv)
          (fun _ hu ↦ by rw [hsingle_neg]; exact (lift K' * J).neg_mem hu)
        rw [hsingle_mul]
        refine TwoSidedIdeal.mul_mem_mul ?_ ((hmem_mk J i b).mp hb)
        rw [hmem_lift]
        intro j; by_cases hij : j = i
        · subst hij; simpa [single] using ha
        · simp [single, hij, (K' j).zero_mem]
      · refine TwoSidedIdeal.mul_induction_on (p := fun c ↦ ∀ i, c.1 i ∈ proj I i) hx
          (fun a ha b hb i ↦ ?_) (fun i ↦ (proj I i).zero_mem)
          (fun _ _ hu hv i ↦ (proj I i).add_mem (hu i) (hv i))
          (fun _ hu i ↦ (proj I i).neg_mem (hu i))
        rw [(hK i).2]
        exact TwoSidedIdeal.mul_mem_mul ((hmem_lift K' a).mp ha i) ((hmem_proj J b).mp hb i)
  · intro I J
    refine ⟨eq_top_iff.mpr fun x _ ↦ ?_, eq_top_iff.mpr fun x _ ↦ ?_⟩
    · rw [hsum_supp x]
      refine Finset.sum_induction _ (· ∈ impL I J ⊔ impL J I)
        (fun _ _ ↦ (impL I J ⊔ impL J I).add_mem) (impL I J ⊔ impL J I).zero_mem fun i _ ↦ ?_
      have hxi : x.1 i ∈ impL (proj I i) (proj J i) ⊔ impL (proj J i) (proj I i) :=
        ((h i).satisfiesPBLR2 _ _).1 ▸ TwoSidedIdeal.mem_top (R i)
      rcases TwoSidedIdeal.mem_sup.mp hxi with ⟨u, hu, v, hv, huv⟩
      rw [← huv, hsingle_add]
      refine TwoSidedIdeal.add_mem _ (TwoSidedIdeal.mem_sup_left ?_)
        (TwoSidedIdeal.mem_sup_right ?_)
      · exact (hmem_mk (impL I J) i u).mp ((hmem_impL_proj I J i u).mpr hu)
      · exact (hmem_mk (impL J I) i v).mp ((hmem_impL_proj J I i v).mpr hv)
    · rw [hsum_supp x]
      refine Finset.sum_induction _ (· ∈ impR I J ⊔ impR J I)
        (fun _ _ ↦ (impR I J ⊔ impR J I).add_mem) (impR I J ⊔ impR J I).zero_mem fun i _ ↦ ?_
      have hxi : x.1 i ∈ impR (proj I i) (proj J i) ⊔ impR (proj J i) (proj I i) :=
        ((h i).satisfiesPBLR2 _ _).2 ▸ TwoSidedIdeal.mem_top (R i)
      rcases TwoSidedIdeal.mem_sup.mp hxi with ⟨u, hu, v, hv, huv⟩
      rw [← huv, hsingle_add]
      refine TwoSidedIdeal.add_mem _ (TwoSidedIdeal.mem_sup_left ?_)
        (TwoSidedIdeal.mem_sup_right ?_)
      · exact (hmem_mk (impR I J) i u).mp ((hmem_impR_proj I J i u).mpr hu)
      · exact (hmem_mk (impR J I) i v).mp ((hmem_impR_proj J I i v).mpr hv)

/-- Transfer of `IsPseudoBLRing` along a non-unital ring isomorphism `e : A ≃+* B`. -/
theorem IsPseudoBLRing.of_ringEquiv {A B : Type*} [NonUnitalRing A] [NonUnitalRing B]
    (e : A ≃+* B) (h : IsPseudoBLRing A) : IsPseudoBLRing B := by
  have hsurj : Function.Surjective e := e.surjective
  have hsurj_symm : Function.Surjective e.symm := e.symm.surjective
  have hgen : IsGeneratedByIdempotents B := by
    intro y
    obtain ⟨f, hff, hfx, hxf⟩ := h.isGeneratedByIdempotents (e.symm y)
    refine ⟨e f, ?_, ?_, ?_⟩
    · rw [← map_mul e, hff]
    · calc
        e f * y = e f * e (e.symm y) := by rw [e.apply_symm_apply]
        _ = e (f * e.symm y) := (map_mul e f (e.symm y)).symm
        _ = e (e.symm y) := by rw [hfx]
        _ = y := e.apply_symm_apply y
    · calc
        y * e f = e (e.symm y) * e f := by rw [e.apply_symm_apply]
        _ = e (e.symm y * f) := (map_mul e (e.symm y) f).symm
        _ = e (e.symm y) := by rw [hxf]
        _ = y := e.apply_symm_apply y
  have hmap_impL : ∀ I J : TwoSidedIdeal B,
      impL I J = (impL (I.map e.symm) (J.map e.symm)).map e := by
    intro I J
    ext y
    rw [mem_impL_iff, TwoSidedIdeal.mem_map_iff_of_surjective _ hsurj]
    refine ⟨fun hy ↦ ⟨e.symm y, mem_impL_iff.mpr fun a ha ↦ ?_, e.apply_symm_apply y⟩, ?_⟩
    · obtain ⟨b, hbI, rfl⟩ := (TwoSidedIdeal.mem_map_iff_of_surjective _ hsurj_symm).mp ha
      rw [TwoSidedIdeal.mem_map_iff_of_surjective _ hsurj_symm]
      exact ⟨y * b, hy b hbI, map_mul e.symm y b⟩
    · rintro ⟨x, hx, rfl⟩ b hbI
      have hxb := mem_impL_iff.mp hx (e.symm b)
        ((TwoSidedIdeal.mem_map_iff_of_surjective _ hsurj_symm).mpr ⟨b, hbI, rfl⟩)
      obtain ⟨c, hcJ, hce⟩ := (TwoSidedIdeal.mem_map_iff_of_surjective _ hsurj_symm).mp hxb
      have hc : c = e x * b := by
        apply e.symm.injective
        rw [map_mul e.symm, e.symm_apply_apply, hce]
      exact hc ▸ hcJ
  have hmap_impR : ∀ I J : TwoSidedIdeal B,
      impR I J = (impR (I.map e.symm) (J.map e.symm)).map e := by
    intro I J
    ext y
    rw [mem_impR_iff, TwoSidedIdeal.mem_map_iff_of_surjective _ hsurj]
    refine ⟨fun hy ↦ ⟨e.symm y, mem_impR_iff.mpr fun a ha ↦ ?_, e.apply_symm_apply y⟩, ?_⟩
    · obtain ⟨b, hbI, rfl⟩ := (TwoSidedIdeal.mem_map_iff_of_surjective _ hsurj_symm).mp ha
      rw [TwoSidedIdeal.mem_map_iff_of_surjective _ hsurj_symm]
      exact ⟨b * y, hy b hbI, map_mul e.symm b y⟩
    · rintro ⟨x, hx, rfl⟩ b hbI
      have hbx := mem_impR_iff.mp hx (e.symm b)
        ((TwoSidedIdeal.mem_map_iff_of_surjective _ hsurj_symm).mpr ⟨b, hbI, rfl⟩)
      obtain ⟨c, hcJ, hce⟩ := (TwoSidedIdeal.mem_map_iff_of_surjective _ hsurj_symm).mp hbx
      have hc : c = b * e x := by
        apply e.symm.injective
        rw [map_mul e.symm, e.symm_apply_apply, hce]
      exact hc ▸ hcJ
  have hsymm_map : ∀ I : TwoSidedIdeal B, (I.map e.symm).map e = I := by
    intro I; ext y
    simp only [TwoSidedIdeal.mem_map_iff_of_surjective _ hsurj,
      TwoSidedIdeal.mem_map_iff_of_surjective _ hsurj_symm]
    refine ⟨?_, fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
    rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    rw [e.apply_symm_apply]
    exact hb
  refine ⟨hgen, fun I J ↦ ⟨?_, ?_⟩, fun I J ↦ ⟨?_, ?_⟩⟩
  · calc
      I ⊓ J = ((I.map e.symm).map e) ⊓ ((J.map e.symm).map e) := by rw [hsymm_map, hsymm_map]
      _ = (I.map e.symm ⊓ J.map e.symm).map e := by
        ext y; simp only [TwoSidedIdeal.mem_inf, TwoSidedIdeal.mem_map_iff_of_surjective _ hsurj]
        refine ⟨?_, fun ⟨x, ⟨hx1, hx2⟩, hxy⟩ ↦ ⟨⟨x, hx1, hxy⟩, ⟨x, hx2, hxy⟩⟩⟩
        rintro ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hx₂₁⟩⟩
        have h12 : x₁ = x₂ := e.injective hx₂₁.symm
        exact ⟨x₁, ⟨hx₁, h12 ▸ hx₂⟩, rfl⟩
      _ = (I.map e.symm * impR (I.map e.symm) (J.map e.symm)).map e :=
        congrArg _ (h.satisfiesPBLR1 _ _).1
      _ = (I.map e.symm).map e * (impR (I.map e.symm) (J.map e.symm)).map e :=
        TwoSidedIdeal.map_mul_of_surjective _ hsurj _ _
      _ = I * impR I J := by rw [hsymm_map, ← hmap_impR]
  · calc
      I ⊓ J = ((I.map e.symm).map e) ⊓ ((J.map e.symm).map e) := by rw [hsymm_map, hsymm_map]
      _ = (I.map e.symm ⊓ J.map e.symm).map e := by
        ext y; simp only [TwoSidedIdeal.mem_inf, TwoSidedIdeal.mem_map_iff_of_surjective _ hsurj]
        refine ⟨?_, fun ⟨x, ⟨hx1, hx2⟩, hxy⟩ ↦ ⟨⟨x, hx1, hxy⟩, ⟨x, hx2, hxy⟩⟩⟩
        rintro ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hx₂₁⟩⟩
        have h12 : x₁ = x₂ := e.injective hx₂₁.symm
        exact ⟨x₁, ⟨hx₁, h12 ▸ hx₂⟩, rfl⟩
      _ = (impL (I.map e.symm) (J.map e.symm) * I.map e.symm).map e :=
        congrArg _ (h.satisfiesPBLR1 _ _).2
      _ = (impL (I.map e.symm) (J.map e.symm)).map e * (I.map e.symm).map e :=
        TwoSidedIdeal.map_mul_of_surjective _ hsurj _ _
      _ = impL I J * I := by rw [hsymm_map, ← hmap_impL]
  · rw [hmap_impL, hmap_impL, ← TwoSidedIdeal.map_sup, (h.satisfiesPBLR2 _ _).1,
      TwoSidedIdeal.map_top_of_surjective _ hsurj]
  · rw [hmap_impR, hmap_impR, ← TwoSidedIdeal.map_sup, (h.satisfiesPBLR2 _ _).2,
      TwoSidedIdeal.map_top_of_surjective _ hsurj]

/-- Proposition 3.20(3) (`\label{prop3'}`): any surjective homomorphic image of a pseudo BL-ring
is a pseudo BL-ring. -/
theorem IsPseudoBLRing.of_surjective {A B : Type*} [NonUnitalRing A] [NonUnitalRing B]
    (h : IsPseudoBLRing A) (f : A →ₙ+* B) (hf : Function.Surjective f) : IsPseudoBLRing B :=
  (h.quotient (TwoSidedIdeal.ker f)).of_ringEquiv
    (TwoSidedIdeal.quotientKerEquivOfSurjective f hf)

end ClosureOperations

section BaerAndVonNeumann

/-- Definition 3.21 (`\label{def5}`): a unital ring `R` is a *Von Neumann ring* if `R ⧸ P` is a
division ring (nontrivial with every nonzero element a unit) for every prime two-sided ideal `P`
of `R`. -/
def IsVonNeumannRing (R : Type*) [Ring R] : Prop :=
  ∀ P : TwoSidedIdeal R, P.IsPrime → Nontrivial (R ⧸ P) ∧ ∀ x : R ⧸ P, x ≠ 0 → IsUnit x

/-- Definition 3.22: a (possibly non-unital) ring `R` is a *noncommutative Baer ring* if for every
two-sided ideal `I` of `R`, there exist idempotents `e, e' : R` such that `annihilatorL I = eR` and
`annihilatorR I = Re'`. -/
def IsBaerRing (R : Type*) [NonUnitalRing R] : Prop :=
  ∀ I : TwoSidedIdeal R,
    (∃ e : R, e * e = e ∧ (annihilatorL I : Set R) = Set.range (fun r ↦ e * r)) ∧
      (∃ e' : R, e' * e' = e' ∧ (annihilatorR I : Set R) = Set.range (fun r ↦ r * e'))

/-- Lemma 3.24 (`\label{lem6}`): if `I ⊓ J = ⊥` are disjoint two-sided ideals of `R`, then
`I ≤ annihilatorL J` and `I ≤ annihilatorR J`. -/
theorem le_annihilatorL_of_inf_eq_bot {R : Type*} [NonUnitalRing R]
    {I J : TwoSidedIdeal R} (h : I ⊓ J = ⊥) : I ≤ annihilatorL J := fun x hx ↦
  mem_annihilatorL_iff.mpr fun a ha ↦ (TwoSidedIdeal.mem_bot R).mp <|
    h ▸ (TwoSidedIdeal.mem_inf R).mpr ⟨I.mul_mem_right x a hx, J.mul_mem_left x a ha⟩

/-- Lemma 3.24 (`\label{lem6}`, right form): if `I ⊓ J = ⊥`, then `I ≤ annihilatorR J`. -/
theorem le_annihilatorR_of_inf_eq_bot {R : Type*} [NonUnitalRing R]
    {I J : TwoSidedIdeal R} (h : I ⊓ J = ⊥) : I ≤ annihilatorR J := fun x hx ↦
  mem_annihilatorR_iff.mpr fun a ha ↦ (TwoSidedIdeal.mem_bot R).mp <|
    h ▸ (TwoSidedIdeal.mem_inf R).mpr ⟨I.mul_mem_left a x hx, J.mul_mem_right a x ha⟩

/-- Proposition 3.25 (`\label{prop6}`): in a reduced unital ring `R`, `PBLR-3` holds if and only
if `R` is a noncommutative Baer ring. -/
theorem satisfiesPBLR3_iff_isBaerRing (R : Type*) [Ring R] [IsReduced R] :
    SatisfiesPBLR3 R ↔ IsBaerRing R := by
  refine ⟨fun hp3 K ↦ ⟨?_, ?_⟩, fun hbaer I J hIJ ↦ ⟨?_, ?_⟩⟩
  · have hdisj : K ⊓ annihilatorL K = ⊥ := eq_bot_iff.mpr fun (z : R) hz ↦ by
      rcases (TwoSidedIdeal.mem_inf R).mp hz with ⟨hzK, hzL⟩
      have hzz : z * z = 0 := mem_annihilatorL_iff.mp hzL z hzK
      rw [TwoSidedIdeal.mem_bot]
      exact IsReduced.eq_zero z ⟨2, by simpa [sq] using hzz⟩
    have htop := (hp3 K (annihilatorL K) hdisj).1
    rcases TwoSidedIdeal.mem_sup.mp (htop ▸ TwoSidedIdeal.mem_top R : (1 : R) ∈ _) with
      ⟨k₁, hk₁, k₁', hk₁', hsum⟩
    have hk₁'_k₁ : k₁' * k₁ = 0 := mem_annihilatorL_iff.mp hk₁' k₁ hk₁
    have hk₁_k₁' : k₁ * k₁' = 0 := by
      apply IsReduced.eq_zero (k₁ * k₁')
      refine ⟨2, ?_⟩
      rw [sq, mul_assoc, ← mul_assoc k₁' k₁ k₁', hk₁'_k₁, zero_mul, mul_zero]
    have hk₁_idem : k₁ * k₁ = k₁ := by
      calc
        k₁ * k₁ = k₁ * k₁ + k₁ * k₁' := by rw [hk₁_k₁', add_zero]
        _ = k₁ * (k₁ + k₁') := (mul_add k₁ k₁ k₁').symm
        _ = k₁ * 1 := by rw [hsum]
        _ = k₁ := mul_one k₁
    refine ⟨k₁, hk₁_idem, Set.ext fun x ↦ ⟨fun hx ↦ ⟨x, ?_⟩, ?_⟩⟩
    · have hk₁'x : k₁' * x = 0 := mem_annihilatorL_iff.mp hk₁' x hx
      calc
        k₁ * x = k₁ * x + k₁' * x := by rw [hk₁'x, add_zero]
        _ = (k₁ + k₁') * x := (add_mul k₁ k₁' x).symm
        _ = 1 * x := by rw [hsum]
        _ = x := one_mul x
    · rintro ⟨r, rfl⟩
      exact (annihilatorL K).mul_mem_right k₁ r hk₁
  · have hdisj : K ⊓ annihilatorR K = ⊥ := eq_bot_iff.mpr fun (z : R) hz ↦ by
      rcases (TwoSidedIdeal.mem_inf R).mp hz with ⟨hzK, hzR⟩
      have hzz : z * z = 0 := mem_annihilatorR_iff.mp hzR z hzK
      rw [TwoSidedIdeal.mem_bot]
      exact IsReduced.eq_zero z ⟨2, by simpa [sq] using hzz⟩
    have htop := (hp3 K (annihilatorR K) hdisj).2
    rcases TwoSidedIdeal.mem_sup.mp (htop ▸ TwoSidedIdeal.mem_top R : (1 : R) ∈ _) with
      ⟨k₂, hk₂, k₂', hk₂', hsum⟩
    have hk₂_k₂' : k₂ * k₂' = 0 := mem_annihilatorR_iff.mp hk₂' k₂ hk₂
    have hk₂'_k₂ : k₂' * k₂ = 0 := by
      apply IsReduced.eq_zero (k₂' * k₂)
      refine ⟨2, ?_⟩
      rw [sq, mul_assoc, ← mul_assoc k₂ k₂' k₂, hk₂_k₂', zero_mul, mul_zero]
    have hk₂_idem : k₂ * k₂ = k₂ := by
      calc
        k₂ * k₂ = k₂ * k₂ + k₂' * k₂ := by rw [hk₂'_k₂, add_zero]
        _ = (k₂ + k₂') * k₂ := (add_mul k₂ k₂' k₂).symm
        _ = 1 * k₂ := by rw [hsum]
        _ = k₂ := one_mul k₂
    refine ⟨k₂, hk₂_idem, Set.ext fun x ↦ ⟨fun hx ↦ ⟨x, ?_⟩, ?_⟩⟩
    · have hxk₂' : x * k₂' = 0 := mem_annihilatorR_iff.mp hk₂' x hx
      calc
        x * k₂ = x * k₂ + x * k₂' := by rw [hxk₂', add_zero]
        _ = x * (k₂ + k₂') := (mul_add x k₂ k₂').symm
        _ = x * 1 := by rw [hsum]
        _ = x := mul_one x
    · rintro ⟨r, rfl⟩
      exact (annihilatorR K).mul_mem_left r k₂ hk₂
  · obtain ⟨⟨e, hee, he_range⟩, _⟩ := hbaer J
    have hI_le : I ≤ annihilatorL J := le_annihilatorL_of_inf_eq_bot hIJ
    have h1e : 1 - e ∈ annihilatorL I := by
      refine mem_annihilatorL_iff.mpr fun i hi ↦ ?_
      have hiJ : i ∈ (annihilatorL J : Set R) := hI_le hi
      rw [he_range] at hiJ
      rcases hiJ with ⟨r, rfl⟩
      calc
        (1 - e) * (e * r) = e * r - (e * e) * r := by rw [sub_mul, one_mul, mul_assoc]
        _ = (e - e * e) * r := (sub_mul e (e * e) r).symm
        _ = 0 := by rw [hee, sub_self, zero_mul]
    have he_mem : e ∈ annihilatorL J := by
      change e ∈ (annihilatorL J : Set R)
      rw [he_range]
      exact ⟨1, mul_one e⟩
    rw [← TwoSidedIdeal.one_mem_iff, TwoSidedIdeal.mem_sup]
    exact ⟨1 - e, h1e, e, he_mem, sub_add_cancel 1 e⟩
  · obtain ⟨_, ⟨e', he'e', he'_range⟩⟩ := hbaer J
    have hI_le : I ≤ annihilatorR J := le_annihilatorR_of_inf_eq_bot hIJ
    have h1e' : 1 - e' ∈ annihilatorR I := by
      refine mem_annihilatorR_iff.mpr fun i hi ↦ ?_
      have hiJ : i ∈ (annihilatorR J : Set R) := hI_le hi
      rw [he'_range] at hiJ
      rcases hiJ with ⟨r, rfl⟩
      calc
        (r * e') * (1 - e') = r * e' - r * (e' * e') := by rw [mul_sub, mul_one, mul_assoc]
        _ = r * (e' - e' * e') := (mul_sub r e' (e' * e')).symm
        _ = 0 := by rw [he'e', sub_self, mul_zero]
    have he'_mem : e' ∈ annihilatorR J := by
      change e' ∈ (annihilatorR J : Set R)
      rw [he'_range]
      exact ⟨1, one_mul e'⟩
    rw [← TwoSidedIdeal.one_mem_iff, TwoSidedIdeal.mem_sup]
    exact ⟨1 - e', h1e', e', he'_mem, sub_add_cancel 1 e'⟩

/-- Proposition 3.26 (relative prelinearity from Baer quotient): if `I, J` are two-sided ideals
of a unital ring `R` such that `R ⧸ (I ⊓ J)` is a reduced Baer ring, then
`impL I J ⊔ impL J I = ⊤` and `impR I J ⊔ impR J I = ⊤`. -/
theorem imp_sup_eq_top_of_isBaerRing_quotient {R : Type*} [Ring R] (I J : TwoSidedIdeal R)
    [IsReduced (R ⧸ (I ⊓ J))] (hbaer : IsBaerRing (R ⧸ (I ⊓ J))) :
    impL I J ⊔ impL J I = ⊤ ∧ impR I J ⊔ impR J I = ⊤ := by
  have hp3 : SatisfiesPBLR3 (R ⧸ (I ⊓ J)) :=
    (satisfiesPBLR3_iff_isBaerRing (R ⧸ (I ⊓ J))).mpr hbaer
  have hsurj := TwoSidedIdeal.Quotient.mk_surjective (I ⊓ J)
  let e := TwoSidedIdeal.quotientOrderIsoIci (I ⊓ J)
  have hI_mem : I ∈ Set.Ici (I ⊓ J) := Set.mem_Ici.mpr inf_le_left
  have hJ_mem : J ∈ Set.Ici (I ⊓ J) := Set.mem_Ici.mpr inf_le_right
  let ℐ := e.symm ⟨I, hI_mem⟩
  let 𝒥 := e.symm ⟨J, hJ_mem⟩
  have hℐ𝒥 : ℐ ⊓ 𝒥 = ⊥ := by
    apply e.injective
    apply Subtype.ext
    have hmap : (e (ℐ ⊓ 𝒥)).1 = (e ℐ ⊓ e 𝒥).1 := congrArg Subtype.val (e.map_inf ℐ 𝒥)
    have hbot : (e (⊥ : TwoSidedIdeal (R ⧸ (I ⊓ J)))).1 = I ⊓ J := by
      rw [TwoSidedIdeal.coe_quotientOrderIsoIci_apply, TwoSidedIdeal.comap_bot_eq_ker,
        TwoSidedIdeal.Quotient.ker_mk]
    have hI' : (e ℐ).1 = I := congrArg Subtype.val (e.apply_symm_apply ⟨I, hI_mem⟩)
    have hJ' : (e 𝒥).1 = J := congrArg Subtype.val (e.apply_symm_apply ⟨J, hJ_mem⟩)
    rw [hmap, hbot]
    change (e ℐ).1 ⊓ (e 𝒥).1 = I ⊓ J
    rw [hI', hJ']
  obtain ⟨hL, hR⟩ := hp3 ℐ 𝒥 hℐ𝒥
  have hℐeq : ℐ = I.map (TwoSidedIdeal.Quotient.mk (I ⊓ J)) :=
    TwoSidedIdeal.quotientOrderIsoIci_symm_apply (I ⊓ J) ⟨I, hI_mem⟩
  have h𝒥eq : 𝒥 = J.map (TwoSidedIdeal.Quotient.mk (I ⊓ J)) :=
    TwoSidedIdeal.quotientOrderIsoIci_symm_apply (I ⊓ J) ⟨J, hJ_mem⟩
  have hJI : J ⊓ I = I ⊓ J := inf_comm J I
  have himpLJ : impL J (I ⊓ J) = impL J I := by rw [← hJI, ← impL_inf_self]
  have himpRJ : impR J (I ⊓ J) = impR J I := by rw [← hJI, ← impR_inf_self]
  rw [hℐeq, h𝒥eq, quotient_annihilatorL (I ⊓ J) I, quotient_annihilatorL (I ⊓ J) J,
    ← TwoSidedIdeal.map_sup, ← impL_inf_self I J, himpLJ] at hL
  rw [hℐeq, h𝒥eq, quotient_annihilatorR (I ⊓ J) I, quotient_annihilatorR (I ⊓ J) J,
    ← TwoSidedIdeal.map_sup, ← impR_inf_self I J, himpRJ] at hR
  refine ⟨?_, ?_⟩
  · have hkerL : TwoSidedIdeal.ker (TwoSidedIdeal.Quotient.mk (I ⊓ J)) ≤ impL I J ⊔ impL J I := by
      rw [TwoSidedIdeal.Quotient.ker_mk]
      intro x hx
      refine TwoSidedIdeal.mem_sup_left (mem_impL_iff.mpr fun a _ ↦ ?_)
      exact J.mul_mem_right x a ((TwoSidedIdeal.mem_inf R).mp hx).2
    have htop := congrArg (fun X ↦ X.comap (TwoSidedIdeal.Quotient.mk (I ⊓ J))) hL
    rw [TwoSidedIdeal.comap_map_eq_self_of_ker_le _ hsurj hkerL, TwoSidedIdeal.comap_top] at htop
    exact htop
  · have hkerR : TwoSidedIdeal.ker (TwoSidedIdeal.Quotient.mk (I ⊓ J)) ≤ impR I J ⊔ impR J I := by
      rw [TwoSidedIdeal.Quotient.ker_mk]
      intro x hx
      refine TwoSidedIdeal.mem_sup_left (mem_impR_iff.mpr fun a _ ↦ ?_)
      exact J.mul_mem_left a x ((TwoSidedIdeal.mem_inf R).mp hx).2
    have htop := congrArg (fun X ↦ X.comap (TwoSidedIdeal.Quotient.mk (I ⊓ J))) hR
    rw [TwoSidedIdeal.comap_map_eq_self_of_ker_le _ hsurj hkerR, TwoSidedIdeal.comap_top] at htop
    exact htop

private lemma mul_comm_eq_zero_of_isReduced {R : Type*} [Ring R] [IsReduced R]
    {x y : R} (h : x * y = 0) : y * x = 0 :=
  IsReduced.eq_zero (y * x) ⟨2, by rw [sq, mul_assoc, ← mul_assoc x y x, h, zero_mul, mul_zero]⟩

private lemma mul_mul_eq_zero_of_isReduced {R : Type*} [Ring R] [IsReduced R]
    {x y : R} (r : R) (h : x * y = 0) : x * r * y = 0 := by
  have hyx : y * x = 0 := mul_comm_eq_zero_of_isReduced h
  refine IsReduced.eq_zero (x * r * y) ⟨2, ?_⟩
  calc
    (x * r * y) ^ 2 = (x * r) * (y * x) * (r * y) := by rw [sq]; simp only [mul_assoc]
    _ = 0 := by rw [hyx, mul_zero, zero_mul]

private lemma mul_swap_eq_zero_of_isReduced {R : Type*} [Ring R] [IsReduced R]
    {a b c : R} (h : a * b * c = 0) : a * c * b = 0 := by
  have hcab : (c * a) * b = 0 := by
    rw [mul_assoc]
    exact mul_comm_eq_zero_of_isReduced h
  have hc_acb : c * (a * c * b) = 0 := by
    have h1 := mul_mul_eq_zero_of_isReduced c hcab
    simpa only [mul_assoc] using h1
  have hcb_acb : c * b * (a * c * b) = 0 := by
    have h1 := mul_mul_eq_zero_of_isReduced b hc_acb
    simpa only [mul_assoc] using h1
  refine IsReduced.eq_zero (a * c * b) ⟨2, ?_⟩
  calc
    (a * c * b) ^ 2 = a * (c * b * (a * c * b)) := by rw [sq]; simp only [mul_assoc]
    _ = 0 := by rw [hcb_acb, mul_zero]

private lemma mul_list_prod_perm_eq_zero_of_isReduced {R : Type*} [Ring R] [IsReduced R]
    {l₁ l₂ : List R} (hp : l₁.Perm l₂) :
    ∀ u v : R, u * l₁.prod * v = 0 → u * l₂.prod * v = 0 := by
  induction hp with
  | nil => exact fun u v h ↦ h
  | cons x _ ih =>
    intro u v h
    simp only [List.prod_cons] at h ⊢
    rw [← mul_assoc u x] at h ⊢
    exact ih (u * x) v h
  | swap y x l =>
    intro u v h
    simp only [List.prod_cons] at h ⊢
    have h0 : (u * x * y) * (l.prod * v) = 0 := by simpa only [mul_assoc] using h
    have h1 : (l.prod * v * u) * x * y = 0 := by
      simpa only [mul_assoc] using mul_comm_eq_zero_of_isReduced h0
    have h2 : (l.prod * v * u) * y * x = 0 := mul_swap_eq_zero_of_isReduced h1
    have h3 : (u * y * x) * (l.prod * v) = 0 :=
      mul_comm_eq_zero_of_isReduced (by simpa only [mul_assoc] using h2)
    simpa only [mul_assoc] using h3
  | trans _ _ ih₁ ih₂ => exact fun u v h ↦ ih₂ u v (ih₁ u v h)

private lemma mul_pow_eq_zero_of_isReduced {R : Type*} [Ring R] [IsReduced R]
    {x y : R} : ∀ k : ℕ, 1 ≤ k → x * y ^ k = 0 → x * y = 0
  | 0, hk, _ => by omega
  | 1, _, h => by simpa only [pow_one] using h
  | k + 2, _, h => by
    have h' : (x * y ^ (k + 1)) * y = 0 := by
      simpa only [pow_succ, mul_assoc] using h
    have hsq : (x * y ^ (k + 1)) ^ 2 = 0 := by
      have h1 := mul_mul_eq_zero_of_isReduced (x * y ^ k) h'
      have h2 : x * y ^ (k + 1) * (x * y ^ k) * y = (x * y ^ (k + 1)) ^ 2 := by
        rw [sq]
        simp only [mul_assoc, ← pow_succ]
      rwa [h2] at h1
    exact mul_pow_eq_zero_of_isReduced (k + 1) (by omega)
      (IsReduced.eq_zero (x * y ^ (k + 1)) ⟨2, hsq⟩)

/-- Claim A for noncommutative Lemma 3.28: in a reduced unital Von Neumann ring `R`, every
element `a` of a prime two-sided ideal `P` is left-annihilated by some `s ∉ P`. -/
private lemma exists_not_mem_mul_eq_zero_of_isVonNeumannRing {R : Type*} [Ring R] [IsReduced R]
    (hvn : IsVonNeumannRing R) {P : TwoSidedIdeal R} (hP : P.IsPrime) {a : R} (ha : a ∈ P) :
    ∃ s : R, s ∉ P ∧ s * a = 0 := by
  classical
  let M : Set R := {m : R | ∃ l : List R, (∀ z ∈ l, z ∉ P ∨ z = a) ∧ l.prod = m}
  have h1M : (1 : R) ∈ M := ⟨[], fun _ hz ↦ (List.not_mem_nil hz).elim, rfl⟩
  have hmulM : ∀ {u v : R}, u ∈ M → v ∈ M → u * v ∈ M := by
    rintro _ _ ⟨l₁, hl₁, rfl⟩ ⟨l₂, hl₂, rfl⟩
    refine ⟨l₁ ++ l₂, fun z hz ↦ ?_, List.prod_append⟩
    rcases List.mem_append.mp hz with h | h
    · exact hl₁ z h
    · exact hl₂ z h
  by_cases h0M : (0 : R) ∈ M
  · rcases h0M with ⟨l, hl, hl0⟩
    have hex_perm : ∀ xs : List R, (∀ z ∈ xs, z ∉ P ∨ z = a) →
        ∃ (l₁ : List R) (k : ℕ), xs.Perm (l₁ ++ List.replicate k a) ∧ ∀ z ∈ l₁, z ∉ P := by
      intro xs hxs
      induction xs with
      | nil => exact ⟨[], 0, .refl _, fun _ hz ↦ (List.not_mem_nil hz).elim⟩
      | cons b xs ih =>
        obtain ⟨l₁, k, hp, hl₁⟩ := ih fun z hz ↦ hxs z (List.mem_cons_of_mem b hz)
        by_cases hba : b = a
        · subst hba
          exact ⟨l₁, k + 1, (hp.cons b).trans List.perm_middle.symm, hl₁⟩
        · have hbP : b ∉ P := (hxs b List.mem_cons_self).resolve_right hba
          refine ⟨b :: l₁, k, hp.cons b, fun z hz ↦ ?_⟩
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hbP
          · exact hl₁ z hz'
    obtain ⟨l₁, k, hperm, hl₁_not_mem⟩ := hex_perm l hl
    have hprod0 : (l₁ ++ List.replicate k a).prod = 0 := by
      have h1l1 : 1 * l.prod * 1 = 0 := by simpa only [one_mul, mul_one] using hl0
      simpa only [one_mul, mul_one] using mul_list_prod_perm_eq_zero_of_isReduced hperm 1 1 h1l1
    have hlist_not_mem : ∀ xs : List R, (∀ z ∈ xs, z ∉ P) → xs.prod ∉ P := by
      intro xs hxs
      induction xs with
      | nil =>
        rw [List.prod_nil]
        exact fun h1 ↦ hP.ne_top ((TwoSidedIdeal.one_mem_iff P).mp h1)
      | cons x xs ih =>
        rw [List.prod_cons]
        have hxP : x ∉ P := hxs x List.mem_cons_self
        have hxsP : xs.prod ∉ P := ih fun z hz ↦ hxs z (List.mem_cons_of_mem x hz)
        intro hmulP
        have hx_ne : TwoSidedIdeal.Quotient.mk P x ≠ 0 :=
          fun h0 ↦ hxP (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp h0)
        obtain ⟨u, hu⟩ := ((hvn P hP).2 _ hx_ne).exists_left_inv
        have hq0 : TwoSidedIdeal.Quotient.mk P (x * xs.prod) = 0 :=
          TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr hmulP
        rw [map_mul] at hq0
        have hxs0 : TwoSidedIdeal.Quotient.mk P xs.prod = 0 := by
          calc
            TwoSidedIdeal.Quotient.mk P xs.prod =
                (u * TwoSidedIdeal.Quotient.mk P x) * TwoSidedIdeal.Quotient.mk P xs.prod := by
              rw [hu, one_mul]
            _ = u * (TwoSidedIdeal.Quotient.mk P x * TwoSidedIdeal.Quotient.mk P xs.prod) :=
              mul_assoc _ _ _
            _ = 0 := by rw [hq0, mul_zero]
        exact hxsP (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp hxs0)
    have hl₁P : l₁.prod ∉ P := hlist_not_mem l₁ hl₁_not_mem
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have hlen0 : k = 0 := by omega
      rw [List.prod_append, hlen0, List.replicate_zero, List.prod_nil, mul_one] at hprod0
      exact hl₁P (hprod0 ▸ P.zero_mem)
    rw [List.prod_append, List.prod_replicate] at hprod0
    exact ⟨l₁.prod, hl₁P, mul_pow_eq_zero_of_isReduced k hk_pos hprod0⟩
  · exfalso
    let S : Set (TwoSidedIdeal R) := {Q : TwoSidedIdeal R | ∀ m ∈ M, m ∉ Q}
    have hbotS : (⊥ : TwoSidedIdeal R) ∈ S :=
      fun m hm hmem ↦ h0M ((TwoSidedIdeal.mem_bot R).mp hmem ▸ hm)
    have _ : Nonempty {Q : TwoSidedIdeal R // Q ∈ S} := ⟨⟨⊥, hbotS⟩⟩
    obtain ⟨⟨Q, hQS⟩, hQmax⟩ := zorn_le_nonempty (α := {Q : TwoSidedIdeal R // Q ∈ S})
        fun C hchain hCne ↦ by
      rcases hCne with ⟨I₀, hI₀C⟩
      let U : TwoSidedIdeal R := sSup (Subtype.val '' C)
      have hUS : U ∈ S := by
        intro m hm hmU
        let W : Set R := ⋃ i ∈ C, (i.1 : Set R)
        have h0W : (0 : R) ∈ W := Set.mem_iUnion₂.mpr ⟨I₀, hI₀C, I₀.1.zero_mem⟩
        have haddW : ∀ {x y : R}, x ∈ W → y ∈ W → x + y ∈ W := by
          intro x y hx hy
          rcases Set.mem_iUnion₂.mp hx with ⟨i₁, hi₁, hx₁⟩
          rcases Set.mem_iUnion₂.mp hy with ⟨i₂, hi₂, hy₂⟩
          rcases hchain.total hi₁ hi₂ with h12 | h21
          · exact Set.mem_iUnion₂.mpr ⟨i₂, hi₂, i₂.1.add_mem (h12 hx₁) hy₂⟩
          · exact Set.mem_iUnion₂.mpr ⟨i₁, hi₁, i₁.1.add_mem hx₁ (h21 hy₂)⟩
        have hnegW : ∀ {x : R}, x ∈ W → -x ∈ W := by
          intro x hx
          rcases Set.mem_iUnion₂.mp hx with ⟨i₁, hi₁, hx₁⟩
          exact Set.mem_iUnion₂.mpr ⟨i₁, hi₁, i₁.1.neg_mem hx₁⟩
        have hmulLW : ∀ {x y : R}, y ∈ W → x * y ∈ W := by
          intro x y hy
          rcases Set.mem_iUnion₂.mp hy with ⟨i₁, hi₁, hy₁⟩
          exact Set.mem_iUnion₂.mpr ⟨i₁, hi₁, i₁.1.mul_mem_left x y hy₁⟩
        have hmulRW : ∀ {x y : R}, x ∈ W → x * y ∈ W := by
          intro x y hx
          rcases Set.mem_iUnion₂.mp hx with ⟨i₁, hi₁, hx₁⟩
          exact Set.mem_iUnion₂.mpr ⟨i₁, hi₁, i₁.1.mul_mem_right x y hx₁⟩
        let J : TwoSidedIdeal R := TwoSidedIdeal.mk' W h0W haddW hnegW hmulLW hmulRW
        have hUJ : U ≤ J := sSup_le <| by
          rintro _ ⟨i, hi, rfl⟩ x hx
          exact (TwoSidedIdeal.mem_mk' W h0W haddW hnegW hmulLW hmulRW x).mpr
            (Set.mem_iUnion₂.mpr ⟨i, hi, hx⟩)
        have hmW : m ∈ W := (TwoSidedIdeal.mem_mk' W h0W haddW hnegW hmulLW hmulRW m).mp (hUJ hmU)
        rcases Set.mem_iUnion₂.mp hmW with ⟨i, _, hmi⟩
        exact i.2 m hm hmi
      exact ⟨⟨U, hUS⟩, fun I hIC ↦ le_sSup (Set.mem_image_of_mem Subtype.val hIC)⟩
    have hQprime : Q.IsPrime := by
      rw [TwoSidedIdeal.isPrime_iff_forall_span_singleton_mul_le]
      refine ⟨fun htop ↦ hQS 1 h1M (htop ▸ TwoSidedIdeal.mem_top R), fun x y hxy ↦ ?_⟩
      by_contra hnot
      push Not at hnot
      have hQx : Q < Q ⊔ TwoSidedIdeal.span {x} :=
        lt_of_le_of_ne le_sup_left fun heq ↦
          hnot.1 (heq ▸ TwoSidedIdeal.mem_sup_right (TwoSidedIdeal.subset_span rfl))
      have hQy : Q < Q ⊔ TwoSidedIdeal.span {y} :=
        lt_of_le_of_ne le_sup_left fun heq ↦
          hnot.2 (heq ▸ TwoSidedIdeal.mem_sup_right (TwoSidedIdeal.subset_span rfl))
      have hnotx : Q ⊔ TwoSidedIdeal.span {x} ∉ S := fun hmem ↦
        ne_of_lt hQx (congrArg Subtype.val (hQmax.eq_of_le (b := ⟨_, hmem⟩) hQx.le))
      have hnoty : Q ⊔ TwoSidedIdeal.span {y} ∉ S := fun hmem ↦
        ne_of_lt hQy (congrArg Subtype.val (hQmax.eq_of_le (b := ⟨_, hmem⟩) hQy.le))
      simp only [S, Set.mem_ofPred_eq, not_forall, not_not] at hnotx hnoty
      rcases hnotx with ⟨m₁, hm₁M, hm₁⟩
      rcases hnoty with ⟨m₂, hm₂M, hm₂⟩
      rcases TwoSidedIdeal.mem_sup.mp hm₁ with ⟨q₁, hq₁, s₁, hs₁, rfl⟩
      rcases TwoSidedIdeal.mem_sup.mp hm₂ with ⟨q₂, hq₂, s₂, hs₂, rfl⟩
      apply hQS ((q₁ + s₁) * (q₂ + s₂)) (hmulM hm₁M hm₂M)
      have heq : (q₁ + s₁) * (q₂ + s₂) =
          q₁ * (q₂ + s₂) + s₁ * q₂ + s₁ * s₂ := by
        rw [add_mul, mul_add s₁ q₂ s₂, ← add_assoc]
      rw [heq]
      exact Q.add_mem (Q.add_mem (Q.mul_mem_right q₁ (q₂ + s₂) hq₁)
        (Q.mul_mem_left s₁ q₂ hq₂)) (hxy (TwoSidedIdeal.mul_mem_mul hs₁ hs₂))
    have hQP : Q ≤ P := by
      intro x hxQ
      by_contra hxP
      exact hQS x ⟨[x], fun z hz ↦ Or.inl ((List.mem_singleton.mp hz).symm ▸ hxP), by simp⟩ hxQ
    have haM : a ∈ M := ⟨[a], fun z hz ↦ Or.inr (List.mem_singleton.mp hz), by simp⟩
    have haQ : a ∉ Q := hQS a haM
    have ha_ne : TwoSidedIdeal.Quotient.mk Q a ≠ 0 :=
      fun h0 ↦ haQ (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp h0)
    obtain ⟨u, hu⟩ := ((hvn Q hQprime).2 _ ha_ne).exists_right_inv
    obtain ⟨b, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective Q u
    have h1ab : a * b - 1 ∈ P := hQP <| TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp <| by
      rw [map_sub, map_mul, TwoSidedIdeal.Quotient.mk_one, hu, sub_self]
    have h1P : (1 : R) ∈ P := by
      have := P.sub_mem (P.mul_mem_right a b ha) h1ab
      simpa using this
    exact hP.ne_top ((TwoSidedIdeal.one_mem_iff P).mp h1P)

/-- Lemma 3.28 (`\label{lem7}`, repaired): every reduced unital Von Neumann ring is von Neumann
regular (`∀ a : R, ∃ x : R, a * x * a = a`). -/
theorem IsVonNeumannRing.exists_mul_mul_self_eq {R : Type*} [Ring R] [IsReduced R]
    (hvn : IsVonNeumannRing R) (a : R) : ∃ x : R, a * x * a = a := by
  let L : Ideal Rᵐᵒᵖ :=
    { carrier := {z : Rᵐᵒᵖ | ∃ x s : R, s * a = 0 ∧ z.unop = a * x + s}
      zero_mem' := ⟨0, 0, zero_mul a, by simp⟩
      add_mem' := by
        rintro _ _ ⟨x₁, s₁, hs₁, hz₁⟩ ⟨x₂, s₂, hs₂, hz₂⟩
        refine ⟨x₁ + x₂, s₁ + s₂, by rw [add_mul, hs₁, hs₂, add_zero], ?_⟩
        simp only [MulOpposite.unop_add, hz₁, hz₂, mul_add]
        abel
      smul_mem' := by
        rintro r _ ⟨x, s, hsa, hzu⟩
        refine ⟨x * r.unop, s * r.unop, mul_mul_eq_zero_of_isReduced r.unop hsa, ?_⟩
        rw [smul_eq_mul, MulOpposite.unop_mul, hzu, add_mul, mul_assoc] }
  by_cases h1L : (1 : Rᵐᵒᵖ) ∈ L
  · rcases h1L with ⟨x, s, hsa, h1⟩
    refine ⟨x, ?_⟩
    have h1' : (1 : R) = a * x + s := h1
    calc
      a * x * a = (a * x + s) * a := by rw [add_mul, hsa, add_zero]
      _ = 1 * a := by rw [← h1']
      _ = a := one_mul a
  · exfalso
    have hL_ne : L ≠ ⊤ := fun htop ↦ h1L (htop ▸ Submodule.mem_top)
    obtain ⟨Mop, hMop_max, hLMop⟩ := Ideal.exists_le_maximal L hL_ne
    let P : TwoSidedIdeal R := TwoSidedIdeal.mk' {x : R | ∀ r : R, MulOpposite.op (r * x) ∈ Mop}
      (fun r ↦ by rw [mul_zero]; exact Mop.zero_mem)
      (fun hx hy r ↦ by
        rw [mul_add]; exact Mop.add_mem (hx r) (hy r))
      (fun hx r ↦ by
        rw [mul_neg]; exact Mop.neg_mem (hx r))
      (fun {u x} hx r ↦ by
        rw [← mul_assoc]; exact hx (r * u))
      (fun {x u} hx r ↦ by
        have hmem := Mop.mul_mem_left (MulOpposite.op u) (hx r)
        rw [← MulOpposite.op_mul, mul_assoc] at hmem
        exact hmem)
    have hmemP : ∀ x : R, x ∈ P ↔ ∀ r : R, MulOpposite.op (r * x) ∈ Mop :=
      fun x ↦ TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x
    have h1_not_Mop : (1 : Rᵐᵒᵖ) ∉ Mop :=
      fun h1 ↦ hMop_max.ne_top ((Ideal.eq_top_iff_one Mop).mpr h1)
    have hPprime : P.IsPrime := by
      rw [TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem]
      refine ⟨fun htop ↦ h1_not_Mop ?_, fun x y hxy ↦ ?_⟩
      · have h1P : (1 : R) ∈ P := htop ▸ TwoSidedIdeal.mem_top R
        simpa using (hmemP 1).mp h1P 1
      · by_contra hnot
        push Not at hnot
        rw [hmemP, hmemP] at hnot
        push Not at hnot
        obtain ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩ := hnot
        have hsup : Mop ⊔ Ideal.span {MulOpposite.op (r₁ * x)} = ⊤ := by
          by_contra hne
          have heq := hMop_max.eq_of_le hne le_sup_left
          exact hr₁ (heq ▸ Ideal.mem_sup_right (Submodule.mem_span_singleton_self _))
        have h1_sup : (1 : Rᵐᵒᵖ) ∈ Mop ⊔ Ideal.span {MulOpposite.op (r₁ * x)} :=
          hsup ▸ Submodule.mem_top
        rcases Submodule.mem_sup.mp h1_sup with ⟨m_op, hm_op, s_op, hs_op, hsum_op⟩
        obtain ⟨t_op, rfl⟩ := Submodule.mem_span_singleton.mp hs_op
        have hsumR : m_op.unop + (r₁ * x) * t_op.unop = 1 := by
          have := congrArg MulOpposite.unop hsum_op
          simpa only [MulOpposite.unop_add, smul_eq_mul, MulOpposite.unop_mul,
            MulOpposite.unop_op, MulOpposite.unop_one] using this
        have hxy_in : MulOpposite.op (r₁ * (x * (t_op.unop * r₂) * y)) ∈ Mop :=
          (hmemP _).mp (hxy (t_op.unop * r₂)) r₁
        have hm_in : MulOpposite.op (m_op.unop * (r₂ * y)) ∈ Mop := by
          have h' := Mop.mul_mem_left (MulOpposite.op (r₂ * y)) hm_op
          simpa only [MulOpposite.op_mul, MulOpposite.op_unop] using h'
        have hr₂y : MulOpposite.op (r₂ * y) ∈ Mop := by
          have heq : r₂ * y = m_op.unop * (r₂ * y) + r₁ * (x * (t_op.unop * r₂) * y) := by
            calc
              r₂ * y = 1 * (r₂ * y) := (one_mul _).symm
              _ = (m_op.unop + (r₁ * x) * t_op.unop) * (r₂ * y) := by rw [← hsumR]
              _ = m_op.unop * (r₂ * y) + r₁ * (x * (t_op.unop * r₂) * y) := by
                rw [add_mul]; simp only [mul_assoc]
          rw [heq, MulOpposite.op_add]
          exact Mop.add_mem hm_in hxy_in
        exact hr₂ hr₂y
    have hMop_le_P : ∀ z : R, MulOpposite.op z ∈ Mop → z ∈ P := by
      intro z hz
      by_contra hzP
      have hz_ne : TwoSidedIdeal.Quotient.mk P z ≠ 0 :=
        fun h0 ↦ hzP (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp h0)
      obtain ⟨u, hu⟩ := ((hvn P hPprime).2 _ hz_ne).exists_right_inv
      obtain ⟨w, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective P u
      have hzw1 : z * w - 1 ∈ P := TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp <| by
        rw [map_sub, map_mul, TwoSidedIdeal.Quotient.mk_one, hu, sub_self]
      have hzw1_Mop : MulOpposite.op (z * w - 1) ∈ Mop := by
        simpa only [one_mul] using (hmemP _).mp hzw1 1
      have hzw_Mop : MulOpposite.op (z * w) ∈ Mop := by
        simpa only [MulOpposite.op_mul] using Mop.mul_mem_left (MulOpposite.op w) hz
      have h1Mop : (1 : Rᵐᵒᵖ) ∈ Mop := by
        have := Mop.sub_mem hzw_Mop hzw1_Mop
        simpa only [← MulOpposite.op_sub, sub_sub_cancel, MulOpposite.op_one] using this
      exact h1_not_Mop h1Mop
    have haP : a ∈ P :=
      hMop_le_P a (hLMop ⟨1, 0, zero_mul a, by simp⟩)
    obtain ⟨s, hsP, hsa⟩ := exists_not_mem_mul_eq_zero_of_isVonNeumannRing hvn hPprime haP
    exact hsP (hMop_le_P s (hLMop ⟨0, s, hsa, by simp⟩))

/-- Lemma 3.28 (`\label{lem7}`, repaired): every reduced unital Von Neumann ring is a
multiplication ring. -/
theorem IsVonNeumannRing.isMultiplicationRing {R : Type*} [Ring R] [IsReduced R]
    (hvn : IsVonNeumannRing R) : IsMultiplicationRing R := by
  intro I J hIJ
  refine ⟨I, I, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · intro a ha
    obtain ⟨x, haxa⟩ := hvn.exists_mul_mul_self_eq a
    rw [← haxa]
    exact TwoSidedIdeal.mul_mem_mul (J.mul_mem_right a x (hIJ ha)) ha
  · exact TwoSidedIdeal.mul_le_right
  · intro a ha
    obtain ⟨x, haxa⟩ := hvn.exists_mul_mul_self_eq a
    rw [← haxa, mul_assoc]
    exact TwoSidedIdeal.mul_mem_mul ha (J.mul_mem_left x a (hIJ ha))
  · exact TwoSidedIdeal.mul_le_left

/-- Proposition 3.29 (repaired): a reduced unital Von Neumann ring `R` is a pseudo BL-ring if and
only if for all two-sided ideals `I, J` and all prime ideals `P` of `R`, `impL I J ⊔ impL J I` is
not contained in `P` (equivalently `(impL I J ⊔ impL J I) / P ≠ 0 / P`). -/
theorem IsVonNeumannRing.isPseudoBLRing_iff {R : Type*} [Ring R] [IsReduced R]
    (hvn : IsVonNeumannRing R) :
    IsPseudoBLRing R ↔
      ∀ (I J P : TwoSidedIdeal R), P.IsPrime → ¬ (impL I J ⊔ impL J I ≤ P) := by
  have hmul_comm : ∀ A B : TwoSidedIdeal R, A * B = B * A := by
    have hinf : ∀ A B : TwoSidedIdeal R, A * B = A ⊓ B := fun A B ↦
      le_antisymm TwoSidedIdeal.mul_le_inf fun a ha ↦ by
        rcases (TwoSidedIdeal.mem_inf R).mp ha with ⟨haA, haB⟩
        obtain ⟨x, haxa⟩ := hvn.exists_mul_mul_self_eq a
        rw [← haxa]
        exact TwoSidedIdeal.mul_mem_mul (A.mul_mem_right a x haA) haB
    intro A B
    rw [hinf A B, hinf B A, inf_comm]
  have himp_eq : ∀ A B : TwoSidedIdeal R, impL A B = impR A B := fun A B ↦
    le_antisymm (le_impR_iff.mpr <| by rw [hmul_comm]; exact le_impL_iff.mp le_rfl)
      (le_impL_iff.mpr <| by rw [hmul_comm]; exact le_impR_iff.mp le_rfl)
  refine ⟨fun hpbl I J P hP hle ↦ hP.ne_top ?_, fun hnotle ↦ ?_⟩
  · rw [(hpbl.satisfiesPBLR2 I J).1] at hle
    exact top_le_iff.mp hle
  · refine ⟨isGeneratedByIdempotents_of_ring R,
      satisfiesPBLR1_iff_isMultiplicationRing.mpr hvn.isMultiplicationRing, fun I J ↦ ?_⟩
    suffices hL : impL I J ⊔ impL J I = ⊤ by
      exact ⟨hL, by rw [← himp_eq I J, ← himp_eq J I]; exact hL⟩
    by_contra hne
    obtain ⟨M, hMmax, hleM⟩ := TwoSidedIdeal.exists_le_isMaximal hne
    exact hnotle I J M hMmax.isPrime hleM

end BaerAndVonNeumann

end Papers.arxiv_2104_08907
