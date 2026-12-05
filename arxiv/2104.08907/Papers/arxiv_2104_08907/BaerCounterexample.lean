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

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2104_08907.ClosureRings

/-!
# Boolean Baer-Ideal Counterexamples to Propositions 3.26 & 3.27 (`arXiv:2104.08907`)

This module constructs a complete Boolean reduced commutative Baer ring `BoolTreeFun`
(`List Bool → ZMod 2`) in which **every** two-sided ideal is a Baer ideal (for every choice of
idempotent generators `e a = 1 - a` of `annihilatorL (TwoSidedIdeal.span {a})` and
`annihilatorR (TwoSidedIdeal.span {a})`), yet two ideals `I₁` (supported off the countable dense
branch set `D`) and `I₂` (supported on `D`) fail `PBLR-2` (`impL I₁ I₂ ⊔ impL I₂ I₁ ≠ ⊤`).

This refutes:
- Proposition 3.26 (`arXiv:2104.08907`, lines 521–527): `I₁` and `I₂` are genuine Baer ideals of
  the reduced commutative Baer ring `BoolTreeFun`, yet `impL I₁ I₂ ⊔ impL I₂ I₁ ≠ ⊤`.
- Proposition 3.27 (`arXiv:2104.08907`, lines 528–531): `I₁ ⊓ I₂` is a nonzero proper Baer ideal
  of `BoolTreeFun`, yet the quotient `BoolTreeFun ⧸ (I₁ ⊓ I₂)` is not a Baer ring.

## Main declarations

- `Papers.arxiv_2104_08907.BoolTreeFun`: the Boolean ring `List Bool → ZMod 2`.
- `Papers.arxiv_2104_08907.branchInd`: indicator function of finite prefixes of `α : ℕ → Bool`.
- `Papers.arxiv_2104_08907.isReduced_boolTreeFun`: `IsReduced BoolTreeFun`.
- `Papers.arxiv_2104_08907.isBaerRing_boolTreeFun`: `IsBaerRing BoolTreeFun`.
- `Papers.arxiv_2104_08907.counterexample_prop_3_26_boolean_baer_ideals_not_pblr2`:
  counterexample to Proposition 3.26 on Baer ideals.
- `Papers.arxiv_2104_08907.counterexample_prop_3_27_boolean_baer_ideal_quotient`:
  counterexample to Proposition 3.27 showing a nonzero proper Baer-ideal quotient need not be Baer.

## Source correspondence

- `A_Non_Commutative_generalization_BL-ring.tex`
  (`arXiv:2104.08907`), Propositions 3.26 and 3.27 (lines 467–470, 521–531):
  `counterexample_prop_3_26_boolean_baer_ideals_not_pblr2`,
  `counterexample_prop_3_27_boolean_baer_ideal_quotient`.

## Formalization Notes

See `README.md` (`## Formalization Notes`) for full documentation (and `AlgebraCounterexamples.lean`
for a nonzero proper Baer-ideal quotient failing `IsMultiplicationRing`).
-/

@[expose] public section

namespace Papers.arxiv_2104_08907

section BooleanBaerCounterexample

/-- The complete Boolean ring `List Bool → ZMod 2` of `ZMod 2`-valued functions on finite binary
strings. -/
abbrev BoolTreeFun : Type := List Bool → ZMod 2

/-- Indicator function `List Bool → ZMod 2` equal to `1` on finite prefixes of `α : ℕ → Bool`
and `0` elsewhere. -/
def branchInd (α : ℕ → Bool) : BoolTreeFun :=
  fun w ↦ if ∀ i : Fin w.length, w[i.1] = α i.1 then 1 else 0

@[simp]
lemma branchInd_apply_eq_one_iff (α : ℕ → Bool) (w : List Bool) :
    branchInd α w = 1 ↔ ∀ i : Fin w.length, w[i.1] = α i.1 := by
  unfold branchInd
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h01 ↦ False.elim ((by decide : (0 : ZMod 2) ≠ 1) h01), fun h' ↦ False.elim (h h')⟩

@[simp]
lemma branchInd_apply_eq_zero_iff (α : ℕ → Bool) (w : List Bool) :
    branchInd α w = 0 ↔ ∃ i : Fin w.length, w[i.1] ≠ α i.1 := by
  unfold branchInd
  split_ifs with h
  · exact ⟨fun h10 ↦ False.elim ((by decide : (1 : ZMod 2) ≠ 0) h10),
      fun ⟨i, hi⟩ ↦ False.elim (hi (h i))⟩
  · push Not at h
    exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by decide +revert

private lemma branchInd_ofFn (β : ℕ → Bool) (n : ℕ) :
    branchInd β (List.ofFn fun i : Fin n ↦ β i.1) = 1 := by
  rw [branchInd_apply_eq_one_iff]
  intro i
  simp

private lemma branchInd_ofFn_eq_zero_of_ne {α β : ℕ → Bool} {k n : ℕ}
    (hk : k < n) (hne : α k ≠ β k) :
    branchInd α (List.ofFn fun i : Fin n ↦ β i.1) = 0 := by
  rw [branchInd_apply_eq_zero_iff]
  have hlen : k < (List.ofFn fun i : Fin n ↦ β i.1).length := by simpa using hk
  refine ⟨⟨k, hlen⟩, ?_⟩
  simp [hne.symm]

/-- `BoolTreeFun` is reduced (`a ^ n = 0 → a = 0`). -/
theorem isReduced_boolTreeFun : IsReduced BoolTreeFun := by
  refine ⟨fun a ⟨n, hn⟩ ↦ funext fun w ↦ ?_⟩
  have hnw : (a w) ^ n = 0 := congrFun hn w
  rcases zmod2_cases (a w) with hw | hw
  · exact hw
  · rw [hw, one_pow] at hnw
    exact False.elim ((by decide : (1 : ZMod 2) ≠ 0) hnw)

/-- `BoolTreeFun` is a commutative Baer ring (`IsBaerRing BoolTreeFun`). -/
theorem isBaerRing_boolTreeFun : IsBaerRing BoolTreeFun := by
  classical
  intro I
  let e : BoolTreeFun := fun w ↦ if ∀ a ∈ I, a w = 0 then 1 else 0
  have he2 : e * e = e := funext fun w ↦ by
    change e w * e w = e w
    dsimp [e]
    split_ifs <;> decide
  have hannL : (annihilatorL I : Set BoolTreeFun) = Set.range (fun r ↦ e * r) := by
    ext x
    change x ∈ annihilatorL I ↔ ∃ r : BoolTreeFun, e * r = x
    rw [mem_annihilatorL_iff]
    refine ⟨fun hx ↦ ⟨x, funext fun w ↦ ?_⟩, fun ⟨r, hr⟩ a ha ↦ ?_⟩
    · change e w * x w = x w
      by_cases hI : ∀ a ∈ I, a w = 0
      · have hew : e w = 1 := by dsimp [e]; split_ifs; rfl
        rw [hew, one_mul]
      · push Not at hI
        rcases hI with ⟨a, haI, haw⟩
        have hxa : x w * a w = 0 := congrFun (hx a haI) w
        rcases zmod2_cases (a w) with ha0 | ha1
        · exact False.elim (haw ha0)
        · rw [ha1, mul_one] at hxa
          have hew : e w = 0 := by
            dsimp [e]; split_ifs with h0 <;> [exact False.elim (haw (h0 a haI)); rfl]
          rw [hew, zero_mul, hxa]
    · funext w
      rw [← hr]
      change (e w * r w) * a w = 0
      by_cases hI : ∀ b ∈ I, b w = 0
      · rw [hI a ha, mul_zero]
      · have hew : e w = 0 := by simp [e, hI]
        rw [hew, zero_mul, zero_mul]
  have hannR : (annihilatorR I : Set BoolTreeFun) = Set.range (fun r ↦ r * e) := by
    have heq : annihilatorR I = annihilatorL I := by
      rw [annihilatorR_def, ← commRing_impL_eq_impR I ⊥, ← annihilatorL_def]
    rw [heq, hannL]
    ext x
    constructor <;> rintro ⟨r, rfl⟩ <;> exact ⟨r, mul_comm _ _⟩
  exact ⟨⟨e, he2, hannL⟩, ⟨e, he2, hannR⟩⟩

private lemma mem_twoSidedIdeal_span_comm {R : Type*} [CommRing R] {S : Set R} {x : R}
    (hx : x ∈ TwoSidedIdeal.span S) :
    ∃ (m : ℕ) (r : Fin m → R) (s : Fin m → R), (∀ i, s i ∈ S) ∧ x = ∑ i, r i * s i := by
  let C : Set R :=
    {z : R | ∃ (m : ℕ) (r : Fin m → R) (s : Fin m → R), (∀ i, s i ∈ S) ∧ z = ∑ i, r i * s i}
  have h0 : (0 : R) ∈ C := ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, by simp⟩
  have hadd : ∀ {a b : R}, a ∈ C → b ∈ C → a + b ∈ C := by
    rintro _ _ ⟨m₁, r₁, s₁, hs₁, rfl⟩ ⟨m₂, r₂, s₂, hs₂, rfl⟩
    refine ⟨m₁ + m₂, Fin.addCases r₁ r₂, Fin.addCases s₁ s₂, ?_, ?_⟩
    · intro i
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
      · simpa using hs₁ j
      · simpa using hs₂ j
    · rw [Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ by simp
      · refine Finset.sum_congr rfl fun j _ ↦ by simp
  have hneg : ∀ {a : R}, a ∈ C → -a ∈ C := by
    rintro _ ⟨m, r, s, hs, rfl⟩
    refine ⟨m, fun i ↦ -r i, s, hs, ?_⟩
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ (neg_mul _ _).symm
  have hmulL : ∀ {a b : R}, b ∈ C → a * b ∈ C := by
    rintro a _ ⟨m, r, s, hs, rfl⟩
    refine ⟨m, fun i ↦ a * r i, s, hs, ?_⟩
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ (mul_assoc _ _ _).symm
  have hmulR : ∀ {a b : R}, a ∈ C → a * b ∈ C := by
    rintro a b ha
    rw [mul_comm]
    exact hmulL ha
  let K : TwoSidedIdeal R := TwoSidedIdeal.mk' C h0 hadd hneg hmulL hmulR
  have hSK : S ⊆ K := fun y hy ↦ (TwoSidedIdeal.mem_mk' C h0 hadd hneg hmulL hmulR y).mpr
    ⟨1, fun _ ↦ 1, fun _ ↦ y, fun _ ↦ hy, by simp⟩
  exact (TwoSidedIdeal.mem_mk' C h0 hadd hneg hmulL hmulR x).mp
    (TwoSidedIdeal.span_le.mpr hSK hx)

private lemma idempotent_eq_one_sub_of_annihilatorL (a e : BoolTreeFun)
    (he2 : e * e = e)
    (he : (annihilatorL (TwoSidedIdeal.span {a}) : Set BoolTreeFun) =
      Set.range (fun r ↦ e * r)) :
    e = 1 - a := by
  let e₀ : BoolTreeFun := 1 - a
  have ha2 : a * a = a := funext fun w ↦ by
    change a w * a w = a w
    rcases zmod2_cases (a w) with hw | hw <;> simp [hw]
  have he₀_mem : e₀ ∈ (annihilatorL (TwoSidedIdeal.span {a}) : Set BoolTreeFun) := by
    change e₀ ∈ annihilatorL (TwoSidedIdeal.span {a})
    rw [mem_annihilatorL_iff]
    intro b hb
    rcases mem_twoSidedIdeal_span_comm hb with ⟨m, r, s, hs, rfl⟩
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hsi : s i = a := Set.mem_singleton_iff.mp (hs i)
    rw [hsi, ← mul_assoc, mul_comm e₀ (r i), mul_assoc]
    have he₀a : e₀ * a = 0 := by
      dsimp [e₀]
      calc
        (1 - a) * a = a - a * a := by ring
        _ = 0 := by rw [ha2, sub_self]
    rw [he₀a, mul_zero]
  have he_mem : e ∈ (annihilatorL (TwoSidedIdeal.span {a}) : Set BoolTreeFun) := by
    rw [he]
    exact ⟨1, mul_one e⟩
  have hea0 : e * a = 0 :=
    mem_annihilatorL_iff.mp he_mem a (TwoSidedIdeal.subset_span (Set.mem_singleton a))
  have hee₀ : e = e * e₀ := by
    dsimp [e₀]
    rw [mul_sub, mul_one, hea0, sub_zero]
  rw [he] at he₀_mem
  rcases he₀_mem with ⟨r, hr⟩
  dsimp only at hr
  have he₀_eq : e₀ = e * e₀ := by
    calc
      e₀ = e * r := hr.symm
      _ = (e * e) * r := by rw [he2]
      _ = e * (e * r) := mul_assoc e e r
      _ = e * e₀ := by rw [hr]
  rw [hee₀, ← he₀_eq]

/-- Every two-sided ideal of `BoolTreeFun` satisfies the Baer-ideal congruence condition for
every choice of principal-annihilator idempotent maps `eL, eR`. -/
theorem boolTreeFun_all_baer_ideals :
    ∀ (eL eR : BoolTreeFun → BoolTreeFun),
      (∀ a : BoolTreeFun, eL a * eL a = eL a ∧
        (annihilatorL (TwoSidedIdeal.span {a}) : Set BoolTreeFun) =
          Set.range (fun r ↦ eL a * r)) →
      (∀ a : BoolTreeFun, eR a * eR a = eR a ∧
        (annihilatorR (TwoSidedIdeal.span {a}) : Set BoolTreeFun) =
          Set.range (fun r ↦ r * eR a)) →
      ∀ (I : TwoSidedIdeal BoolTreeFun) (a b : BoolTreeFun),
        a - b ∈ I → eL a - eL b ∈ I ∧ eR a - eR b ∈ I := by
  intro eL eR heL heR I a b hab
  have heLa : eL a = 1 - a := idempotent_eq_one_sub_of_annihilatorL a (eL a)
    (heL a).1 (heL a).2
  have heLb : eL b = 1 - b := idempotent_eq_one_sub_of_annihilatorL b (eL b)
    (heL b).1 (heL b).2
  have hannL_eq : ∀ c : BoolTreeFun,
      (annihilatorR (TwoSidedIdeal.span {c}) : Set BoolTreeFun) =
        (annihilatorL (TwoSidedIdeal.span {c}) : Set BoolTreeFun) := by
    intro c
    have h : annihilatorR (TwoSidedIdeal.span {c}) = annihilatorL (TwoSidedIdeal.span {c}) := by
      rw [annihilatorR_def, ← commRing_impL_eq_impR _ ⊥, ← annihilatorL_def]
    rw [h]
  have heRa : eR a = 1 - a := idempotent_eq_one_sub_of_annihilatorL a (eR a) (heR a).1 <| by
    rw [← hannL_eq a, (heR a).2]
    ext x
    constructor <;> rintro ⟨r, rfl⟩ <;> exact ⟨r, mul_comm _ _⟩
  have heRb : eR b = 1 - b := idempotent_eq_one_sub_of_annihilatorL b (eR b) (heR b).1 <| by
    rw [← hannL_eq b, (heR b).2]
    ext x
    constructor <;> rintro ⟨r, rfl⟩ <;> exact ⟨r, mul_comm _ _⟩
  have hdiff : -(a - b) ∈ I := I.neg_mem hab
  have heq : -(a - b) = (1 - a) - (1 - b) := by ring
  rw [heq] at hdiff
  exact ⟨by rw [heLa, heLb]; exact hdiff, by rw [heRa, heRb]; exact hdiff⟩

/-- Counterexample to Proposition 3.26 (`arXiv:2104.08907`, lines 521–527):
`BoolTreeFun` (`List Bool → ZMod 2`) is a reduced commutative Baer ring in which **every**
two-sided ideal is a Baer ideal (for every choice of idempotent annihilator generators of
principal ideals `(a)*` and `(a)⁻`), yet the ideals `I₁ = span {branchInd α | α ∉ D}` and
`I₂ = span {branchInd β | β ∈ D}` fail `PBLR-2`: `impL I₁ I₂ ⊔ impL I₂ I₁ ≠ ⊤`. -/
theorem counterexample_prop_3_26_boolean_baer_ideals_not_pblr2 :
    let D : Set (ℕ → Bool) := {β | ∃ N : ℕ, ∀ n ≥ N, β n = false}
    let I₁ : TwoSidedIdeal BoolTreeFun := TwoSidedIdeal.span {branchInd α | α ∉ D}
    let I₂ : TwoSidedIdeal BoolTreeFun := TwoSidedIdeal.span {branchInd β | β ∈ D}
    IsReduced BoolTreeFun ∧ IsBaerRing BoolTreeFun ∧
      (∀ (eL eR : BoolTreeFun → BoolTreeFun),
        (∀ a : BoolTreeFun, eL a * eL a = eL a ∧
          (annihilatorL (TwoSidedIdeal.span {a}) : Set BoolTreeFun) =
            Set.range (fun r ↦ eL a * r)) →
        (∀ a : BoolTreeFun, eR a * eR a = eR a ∧
          (annihilatorR (TwoSidedIdeal.span {a}) : Set BoolTreeFun) =
            Set.range (fun r ↦ r * eR a)) →
        ∀ (I : TwoSidedIdeal BoolTreeFun) (a b : BoolTreeFun),
          a - b ∈ I → eL a - eL b ∈ I ∧ eR a - eR b ∈ I) ∧
      impL I₁ I₂ ⊔ impL I₂ I₁ ≠ ⊤ := by
  classical
  intro D I₁ I₂
  refine ⟨isReduced_boolTreeFun, isBaerRing_boolTreeFun, boolTreeFun_all_baer_ideals,
    fun htop ↦ ?_⟩
  · have h1 : (1 : BoolTreeFun) ∈ impL I₁ I₂ ⊔ impL I₂ I₁ := by rw [htop]; trivial
    rcases TwoSidedIdeal.mem_sup.mp h1 with ⟨f, hf, g, hg, hfg⟩
    have hstep : ∀ u : List Bool, ∃ w : List Bool, u <+: w ∧ f w = 1 := by
      intro u
      let β : ℕ → Bool := fun k ↦ if hk : k < u.length then u[k] else false
      have hβD : β ∈ D := ⟨u.length, fun n hn ↦ by
        dsimp [β]; split_ifs with hlt <;> [exact False.elim (by omega); rfl]⟩
      have hβI₂ : branchInd β ∈ I₂ :=
        TwoSidedIdeal.subset_span ⟨β, hβD, rfl⟩
      have hgβ : g * branchInd β ∈ I₁ := mem_impL_iff.mp hg (branchInd β) hβI₂
      rcases mem_twoSidedIdeal_span_comm hgβ with ⟨m, r, s, hs, hsum⟩
      have hα_ex : ∀ i : Fin m, ∃ α : ℕ → Bool, α ∉ D ∧ s i = branchInd α := by
        intro i
        rcases hs i with ⟨α, hα, hsi⟩
        exact ⟨α, hα, hsi.symm⟩
      choose α hαD hαs using hα_ex
      have hne_ex : ∀ i : Fin m, ∃ k : ℕ, α i k ≠ β k := by
        intro i
        by_contra h
        push Not at h
        have heq : α i = β := funext h
        exact hαD i (heq ▸ hβD)
      choose k hk_ne using hne_ex
      let M : ℕ := max u.length ((Finset.univ.sup k) + 1)
      let w : List Bool := List.ofFn fun j : Fin M ↦ β j.1
      have hpref : u <+: w := by
        rw [List.prefix_iff_getElem]
        refine ⟨by simp [w, M], fun j hj ↦ ?_⟩
        have hjM : j < M := lt_of_lt_of_le hj (le_max_left _ _)
        simp [w, β, hj]
      have hgw : g w = 0 := by
        have hLHS : (g * branchInd β) w = g w := by
          change g w * branchInd β w = g w
          rw [branchInd_ofFn, mul_one]
        have hRHS : (∑ i : Fin m, r i * s i) w = 0 := by
          rw [Finset.sum_apply]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          change r i w * (s i) w = 0
          have hkM : k i < M := by
            have hk_le : k i ≤ Finset.univ.sup k := Finset.le_sup (Finset.mem_univ i)
            exact lt_of_lt_of_le (Nat.lt_succ_of_le hk_le) (le_max_right _ _)
          rw [hαs i, branchInd_ofFn_eq_zero_of_ne hkM (hk_ne i), mul_zero]
        have hcon := congrFun hsum w
        rw [hLHS, hRHS] at hcon
        exact hcon
      have hsumw : f w + g w = 1 := congrFun hfg w
      rw [hgw, add_zero] at hsumw
      exact ⟨w, hpref, hsumw⟩
    let stepFun : List Bool → List Bool := fun u ↦ (hstep u).choose
    have hstep_pref : ∀ u : List Bool, u <+: stepFun u := fun u ↦ (hstep u).choose_spec.1
    have hstep_f : ∀ u : List Bool, f (stepFun u) = 1 := fun u ↦ (hstep u).choose_spec.2
    let seq : ℕ → List Bool := Nat.rec [] (fun _ acc ↦ stepFun (acc ++ [true]))
    have hseq_succ : ∀ n : ℕ, seq (n + 1) = stepFun (seq n ++ [true]) := fun _ ↦ rfl
    have hseq_len : ∀ n : ℕ, n ≤ (seq n).length := by
      intro n
      induction n with
      | zero => simp [seq]
      | succ n ih =>
        rw [hseq_succ n]
        have hp : seq n ++ [true] <+: stepFun (seq n ++ [true]) :=
          hstep_pref (seq n ++ [true])
        have hlen := hp.length_le
        simp only [List.length_append, List.length_singleton] at hlen
        omega
    have hseq_mono : ∀ {m n : ℕ}, m ≤ n → seq m <+: seq n := by
      intro m n hmn
      induction n with
      | zero =>
        have hm0 : m = 0 := by omega
        subst hm0
        exact List.prefix_rfl
      | succ n ih =>
        by_cases hmn' : m ≤ n
        · have hp1 : seq m <+: seq n := ih hmn'
          have hp2 : seq n <+: seq n ++ [true] := List.prefix_append (seq n) [true]
          have hp3 : seq n ++ [true] <+: seq (n + 1) := by
            rw [hseq_succ n]; exact hstep_pref (seq n ++ [true])
          exact hp1.trans (hp2.trans hp3)
        · have hmeq : m = n + 1 := by omega
          subst hmeq
          exact List.prefix_rfl
    have hseq_get : ∀ {m n k : ℕ} (hmn : m ≤ n) (hkm : k < (seq m).length),
        (seq n)[k]'(lt_of_lt_of_le hkm (hseq_mono hmn).length_le) = (seq m)[k] := by
      intro m n k hmn hkm
      exact ((List.prefix_iff_getElem).mp (hseq_mono hmn)).2 k hkm |>.symm
    let α : ℕ → Bool :=
      fun k ↦ (seq (k + 1))[k]'(lt_of_lt_of_le (Nat.lt_succ_self k) (hseq_len _))
    have hα_prefix : ∀ (n k : ℕ) (hk : k < (seq n).length), (seq n)[k] = α k := by
      intro n k hk
      by_cases hn : k + 1 ≤ n
      · exact (hseq_get hn (lt_of_lt_of_le (Nat.lt_succ_self k) (hseq_len _)))
      · have hle : n ≤ k + 1 := by omega
        exact (hseq_get hle hk).symm
    have hα_not_D : α ∉ D := by
      rintro ⟨N, hN⟩
      have hlenN : N ≤ (seq N).length := hseq_len N
      have htrue : α (seq N).length = true := by
        have hlt1 : (seq N).length < (seq N ++ [true]).length := by simp
        have hp : seq N ++ [true] <+: seq (N + 1) := by
          rw [hseq_succ N]; exact hstep_pref (seq N ++ [true])
        have hlt2 : (seq N).length < (seq (N + 1)).length := lt_of_lt_of_le hlt1 hp.length_le
        have hget : (seq (N + 1))[(seq N).length] = true := by
          have := (List.prefix_iff_getElem).mp hp |>.2 (seq N).length hlt1
          simpa using this.symm
        rw [← hα_prefix (N + 1) (seq N).length hlt2, hget]
      have hfalse : α (seq N).length = false := hN (seq N).length hlenN
      rw [htrue] at hfalse
      exact Bool.noConfusion hfalse
    have hαI₁ : branchInd α ∈ I₁ := TwoSidedIdeal.subset_span ⟨α, hα_not_D, rfl⟩
    have hfα : f * branchInd α ∈ I₂ := mem_impL_iff.mp hf (branchInd α) hαI₁
    rcases mem_twoSidedIdeal_span_comm hfα with ⟨m, s, t, ht, hsum⟩
    have hβ_ex : ∀ j : Fin m, ∃ β : ℕ → Bool, β ∈ D ∧ t j = branchInd β := by
      intro j
      rcases ht j with ⟨β, hβ, htj⟩
      exact ⟨β, hβ, htj.symm⟩
    choose β hβD hβt using hβ_ex
    have hne_ex : ∀ j : Fin m, ∃ l : ℕ, β j l ≠ α l := by
      intro j
      by_contra h
      push Not at h
      have heq : β j = α := funext h
      exact hα_not_D (heq ▸ hβD j)
    choose l hl_ne using hne_ex
    let n₀ : ℕ := Finset.univ.sup l
    let n : ℕ := n₀ + 1
    have hLHS : (f * branchInd α) (seq n) = 1 := by
      change f (seq n) * branchInd α (seq n) = 1
      have hf_sn : f (seq n) = 1 := by
        dsimp [n]
        rw [hseq_succ n₀]
        exact hstep_f (seq n₀ ++ [true])
      have hbr_sn : branchInd α (seq n) = 1 := by
        rw [branchInd_apply_eq_one_iff]
        intro i
        exact hα_prefix n i.1 i.isLt
      rw [hf_sn, hbr_sn, mul_one]
    have hRHS : (∑ j : Fin m, s j * t j) (seq n) = 0 := by
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      change s j (seq n) * (t j) (seq n) = 0
      have hlj : l j < (seq n).length := by
        have hl_le : l j ≤ n₀ := Finset.le_sup (Finset.mem_univ j)
        exact lt_of_lt_of_le (Nat.lt_succ_of_le hl_le) (hseq_len n)
      have hbr_j : branchInd (β j) (seq n) = 0 := by
        rw [branchInd_apply_eq_zero_iff]
        refine ⟨⟨l j, hlj⟩, ?_⟩
        change (seq n)[l j] ≠ β j (l j)
        rw [hα_prefix n (l j) hlj]
        exact (hl_ne j).symm
      rw [hβt j, hbr_j, mul_zero]
    have hcon := congrFun hsum (seq n)
    rw [hLHS, hRHS] at hcon
    exact (by decide : (1 : ZMod 2) ≠ 0) hcon

/-- Counterexample to Proposition 3.27 (`arXiv:2104.08907`, lines 528–531, non-Baer-quotient part):
`K = I₁ ⊓ I₂` is a nonzero proper two-sided Baer ideal of the reduced commutative Baer ring
`BoolTreeFun` (for every choice of principal-annihilator idempotent maps `eL, eR`), and the
quotient `BoolTreeFun ⧸ K` is reduced yet not a Baer ring (`¬ IsBaerRing (BoolTreeFun ⧸ K)`). -/
theorem counterexample_prop_3_27_boolean_baer_ideal_quotient :
    let D : Set (ℕ → Bool) := {β | ∃ N : ℕ, ∀ n ≥ N, β n = false}
    let I₁ : TwoSidedIdeal BoolTreeFun := TwoSidedIdeal.span {branchInd α | α ∉ D}
    let I₂ : TwoSidedIdeal BoolTreeFun := TwoSidedIdeal.span {branchInd β | β ∈ D}
    let K : TwoSidedIdeal BoolTreeFun := I₁ ⊓ I₂
    IsReduced BoolTreeFun ∧ IsBaerRing BoolTreeFun ∧
      K ≠ ⊥ ∧ K ≠ ⊤ ∧
      (∀ (eL eR : BoolTreeFun → BoolTreeFun),
        (∀ a : BoolTreeFun, eL a * eL a = eL a ∧
          (annihilatorL (TwoSidedIdeal.span {a}) : Set BoolTreeFun) =
            Set.range (fun r ↦ eL a * r)) →
        (∀ a : BoolTreeFun, eR a * eR a = eR a ∧
          (annihilatorR (TwoSidedIdeal.span {a}) : Set BoolTreeFun) =
            Set.range (fun r ↦ r * eR a)) →
        ∀ a b : BoolTreeFun, a - b ∈ K → eL a - eL b ∈ K ∧ eR a - eR b ∈ K) ∧
      IsReduced (BoolTreeFun ⧸ K) ∧
      ¬ IsBaerRing (BoolTreeFun ⧸ K) := by
  classical
  intro D I₁ I₂ K
  have h326 := counterexample_prop_3_26_boolean_baer_ideals_not_pblr2
  have hnot_top : impL I₁ I₂ ⊔ impL I₂ I₁ ≠ ⊤ := h326.2.2.2
  have hK_ne_bot : K ≠ ⊥ := by
    intro hbot
    let α : ℕ → Bool := fun _ ↦ true
    let β : ℕ → Bool := fun _ ↦ false
    have hαD : α ∉ D := by
      rintro ⟨N, hN⟩
      have := hN N le_rfl
      exact Bool.noConfusion this
    have hβD : β ∈ D := ⟨0, fun _ _ ↦ rfl⟩
    let p : BoolTreeFun := branchInd α * branchInd β
    have hpK : p ∈ K := (TwoSidedIdeal.mem_inf _).mpr
      ⟨I₁.mul_mem_right _ _ (TwoSidedIdeal.subset_span ⟨α, hαD, rfl⟩),
        I₂.mul_mem_left _ _ (TwoSidedIdeal.subset_span ⟨β, hβD, rfl⟩)⟩
    rw [hbot, TwoSidedIdeal.mem_bot] at hpK
    have hp_nil : p [] = 1 := by
      change branchInd α [] * branchInd β [] = 1
      have h1 : branchInd α [] = 1 := (branchInd_apply_eq_one_iff α []).mpr fun i ↦ i.elim0
      have h2 : branchInd β [] = 1 := (branchInd_apply_eq_one_iff β []).mpr fun i ↦ i.elim0
      rw [h1, h2, mul_one]
    have hp_zero := congrFun hpK []
    rw [hp_nil] at hp_zero
    exact (by decide : (1 : ZMod 2) ≠ 0) hp_zero
  have hK_ne_top : K ≠ ⊤ := by
    intro htop
    have h1I₁ : (1 : BoolTreeFun) ∈ I₁ :=
      ((TwoSidedIdeal.mem_inf _).mp (htop ▸ TwoSidedIdeal.mem_top _)).1
    have hI₁_top : I₁ = ⊤ := (TwoSidedIdeal.one_mem_iff I₁).mp h1I₁
    have himp : impL I₂ I₁ = ⊤ := eq_top_iff.mpr fun x _ ↦
      mem_impL_iff.mpr fun a _ ↦ hI₁_top ▸ TwoSidedIdeal.mem_top _
    exact hnot_top (by rw [himp, sup_top_eq])
  have hredQ : IsReduced (BoolTreeFun ⧸ K) := by
    refine ⟨fun y ⟨n, hn⟩ ↦ ?_⟩
    obtain ⟨x, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective K y
    have hx_idem : x * x = x := funext fun w ↦ by
      change x w * x w = x w
      rcases zmod2_cases (x w) with hw | hw <;> simp [hw]
    have hmk_idem : TwoSidedIdeal.Quotient.mk K x * TwoSidedIdeal.Quotient.mk K x =
        TwoSidedIdeal.Quotient.mk K x := by
      rw [← map_mul, hx_idem]
    cases n with
    | zero =>
      rw [pow_zero] at hn
      calc
        TwoSidedIdeal.Quotient.mk K x = 1 * TwoSidedIdeal.Quotient.mk K x := (one_mul _).symm
        _ = 0 * TwoSidedIdeal.Quotient.mk K x := by rw [hn]
        _ = 0 := zero_mul _
    | succ m =>
      have hpow : ∀ k : ℕ, (TwoSidedIdeal.Quotient.mk K x) ^ (k + 1) =
          TwoSidedIdeal.Quotient.mk K x := by
        intro k
        induction k with
        | zero => exact pow_one _
        | succ k ih => rw [pow_succ, ih, hmk_idem]
      rwa [hpow m] at hn
  refine ⟨isReduced_boolTreeFun, isBaerRing_boolTreeFun, hK_ne_bot, hK_ne_top,
    fun eL eR heL heR a b hab ↦ boolTreeFun_all_baer_ideals eL eR heL heR K a b hab,
    hredQ, fun hbaer ↦ ?_⟩
  have : IsReduced (BoolTreeFun ⧸ (I₁ ⊓ I₂)) := hredQ
  exact hnot_top (imp_sup_eq_top_of_isBaerRing_quotient I₁ I₂ hbaer).1

end BooleanBaerCounterexample

end Papers.arxiv_2104_08907
