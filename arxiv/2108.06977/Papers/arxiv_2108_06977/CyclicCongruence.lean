module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Bovdi, Attila Maroti, "On partial
   augmentations of elements in integral group rings", arXiv:2108.06977,
   https://arxiv.org/abs/2108.06977, DOI: https://doi.org/10.1142/s0219498823501724. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.RingTheory.Nilpotent.Defs
public import Papers.arxiv_2108_06977.CyclicOrbits

/-!
# Proof of Theorem 2 and Nilpotent Partial-Augmentation Congruences

This module formalizes the proof of Theorem 2 (``, Equation `(2)`), Equations
`(4)`–`(6)`, the nilpotent specializations, and an explicit non-abelian `Equiv.Perm (Fin 3)`
nilpotent witness from Sections 1 and 2 of Victor Bovdi and Attila Maróti,
*On partial augmentations of elements in integral group rings* (`arXiv:2108.06977`,
`main.tex`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2108_06977.theorem2`,
  `Papers.arxiv_2108_06977.theorem2_of_pow_eq`: for any group `G`, `u : MonoidAlgebra ℤ G`,
  prime `p`, `q = q' * m > 0` with `m = ordProj[p] q` (the `p`-part of `q`) and `¬ p ∣ q'`, and
  `s : G`, `MonoidAlgebra.partialAugmentation s (u ^ q)` is congruent modulo `p` to
  `∑ t ∈ q'.divisors, ∑ r ∈ t.divisors, μ(r) * conjClassSumWhere (hasRootPowConj s (q * r / t) m)
  (u ^ q')`.
* `Papers.arxiv_2108_06977.theorem2_of_pow_eq_zero`,
  `Papers.arxiv_2108_06977.theorem2_nilpotent`: nilpotent specializations when `u ^ q = 0` or
  when `IsNilpotent u` has nilpotency index `q' < nilpotencyClass u ≤ q`.
* `Papers.arxiv_2108_06977.permFinThreeNilpotent`,
  `Papers.arxiv_2108_06977.permFinThreeNilpotent_witness`: explicit nonzero square-zero element
  in `MonoidAlgebra ℤ (Equiv.Perm (Fin 3))` instantiating `theorem2_nilpotent`.

## Source correspondence

* Section 1, lines 118–130 (``, ``, and nilpotent remark):
  `theorem2`, `theorem2_of_pow_eq`, `theorem2_of_pow_eq_zero`, `theorem2_nilpotent`,
  `permFinThreeNilpotent_witness`.
* Section 2, lines 155–198 (`Proof of Theorem 2`, ``, ``,
  ``):
  `theorem2_of_pow_eq`, `theorem2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_06977

open MonoidAlgebra

attribute [local instance] cyclicShiftAction

/-! ### 1. Periodic Tuple Reduction Helpers -/

section PeriodicHelpers

private lemma periodic_mod_eq {q q' : ℕ} [NeZero q] {α : Type*}
    (hq' : 0 < q') (hdvd : q' ∣ q) {f : Fin q → α}
    (hper : ∀ i : Fin q, f (i + Fin.ofNat q q') = f i) (i : Fin q) :
    f i = f ⟨i.1 % q', Nat.lt_of_lt_of_le (Nat.mod_lt i.1 hq')
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hdvd)⟩ := by
  have hstep : ∀ (k : ℕ) (x : Fin q), f (x + Fin.ofNat q (k * q')) = f x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      have hadd : x + Fin.ofNat q ((k + 1) * q') =
          (x + Fin.ofNat q (k * q')) + Fin.ofNat q q' := by
        ext
        simp only [Fin.val_add, Fin.val_ofNat]
        calc (x.val + (k + 1) * q' % q) % q
          _ = (x.val + (k * q' + q')) % q := by rw [Nat.add_mod_mod, Nat.succ_mul]
          _ = (x.val + ((k * q' % q + q' % q) % q)) % q := by rw [← Nat.add_mod, Nat.add_mod_mod]
          _ = ((x.val + k * q' % q) % q + q' % q) % q := by
            rw [Nat.add_mod_mod, Nat.mod_add_mod, add_assoc]
      rw [hadd, hper, ih]
  have hi_eq : i = ⟨i.1 % q', Nat.lt_of_lt_of_le (Nat.mod_lt i.1 hq')
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hdvd)⟩ +
      Fin.ofNat q (i.1 / q' * q') := by
    ext
    simp only [Fin.val_add, Fin.val_ofNat]
    rw [Nat.add_mod_mod]
    have hsum : i.1 % q' + i.1 / q' * q' = i.1 := by
      have hdiv := Nat.div_add_mod i.1 q'
      nlinarith
    rw [hsum, Nat.mod_eq_of_lt i.2]
  conv_lhs => rw [hi_eq]
  exact hstep (i.1 / q') _

private lemma prod_eq_pow_of_periodic {q q' m : ℕ} [NeZero q] {α : Type*} {R : Type*}
    [CommMonoid R] (hq' : 0 < q') (hm : 0 < m) (hqm : q = q' * m)
    (w : α → R) {f : Fin q → α} (hper : ∀ i : Fin q, f (i + Fin.ofNat q q') = f i) :
    (∏ j : Fin q, w (f j)) =
      (∏ j : Fin q', w (f ⟨j.1, Nat.lt_of_lt_of_le j.2
        (hqm ▸ Nat.le_mul_of_pos_right q' hm)⟩)) ^ m := by
  let g_base : Fin q' → R := fun j ↦
    w (f ⟨j.1, Nat.lt_of_lt_of_le j.2 (hqm ▸ Nat.le_mul_of_pos_right q' hm)⟩)
  let g_cast : Fin (q' * m) → R := fun i ↦ w (f (Fin.cast hqm.symm i))
  have h1 : (∏ j : Fin q, w (f j)) = tupleProd g_cast := by
    have hlist : List.ofFn (fun j : Fin q ↦ w (f j)) = List.ofFn g_cast :=
      List.ext_getElem (by simp [hqm]) fun n hn₁ hn₂ ↦ by simp [g_cast]
    rw [tupleProd_def, ← hlist, List.prod_ofFn]
  have h2 : (∏ j : Fin q', g_base j) = tupleProd g_base := by
    rw [tupleProd_def, List.prod_ofFn]
  rw [h1, h2]
  refine tupleProd_eq_pow_of_periodic hq' g_base m g_cast fun i ↦ ?_
  dsimp only [g_cast, g_base]
  congr 1
  exact periodic_mod_eq hq' ⟨m, hqm⟩ hper (Fin.cast hqm.symm i)

private lemma orbit_sum_eq_mul_card {q : ℕ} [NeZero q] {α : Type*}
    {P : (Fin q → α) → Prop} (hP : ∀ (r : Fin q) (f : Fin q → α), P (r +ᵥ f) ↔ P f)
    {W : (Fin q → α) → ℤ} (hW : ∀ (r : Fin q) (f : Fin q → α), W (r +ᵥ f) = W f)
    [Fintype α] [DecidablePred P] (t : ℕ) :
    ∃ z : ℤ,
      (∑ f : Fin q → α with P f ∧ Nat.card (AddAction.orbit (Fin q) f) = t, W f) =
        (t : ℤ) * z := by
  classical
  let orbLen (f : Fin q → α) : ℕ := Nat.card (AddAction.orbit (Fin q) f)
  have horb_vadd : ∀ (r : Fin q) (f : Fin q → α), orbLen (r +ᵥ f) = orbLen f := by
    intro r f
    dsimp only [orbLen]
    have hset : AddAction.orbit (Fin q) (r +ᵥ f) = AddAction.orbit (Fin q) f := by
      ext y
      simp only [AddAction.mem_orbit_iff]
      refine ⟨fun ⟨c, hc⟩ ↦ ⟨c + r, by rwa [add_vadd]⟩,
        fun ⟨c, hc⟩ ↦ ⟨c - r, by rw [sub_eq_add_neg, add_vadd, neg_vadd_vadd, hc]⟩⟩
    rw [hset]
  let rel := AddAction.orbitRel (Fin q) (Fin q → α)
  let Ω := Quotient rel
  let _ : Fintype Ω := Fintype.ofFinite Ω
  let qP : Ω → Prop := Quotient.lift P fun f₁ f₂ h ↦ by
    obtain ⟨r, rfl⟩ := h; exact propext (hP r f₂)
  let qLen : Ω → ℕ := Quotient.lift orbLen fun f₁ f₂ h ↦ by
    obtain ⟨r, rfl⟩ := h; exact horb_vadd r f₂
  let qW : Ω → ℤ := Quotient.lift W fun f₁ f₂ h ↦ by
    obtain ⟨r, rfl⟩ := h; exact hW r f₂
  let validOrbits : Finset Ω := Finset.univ.filter fun ω ↦ qP ω ∧ qLen ω = t
  refine ⟨∑ ω ∈ validOrbits, qW ω, ?_⟩
  rw [Finset.mul_sum]
  have hpart := (Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter fun f : Fin q → α ↦ P f ∧ orbLen f = t)
    (t := validOrbits)
    (g := Quotient.mk rel)
    (fun f hf ↦ by
      rw [Finset.mem_filter] at hf ⊢
      exact ⟨Finset.mem_univ _, hf.2⟩)
    W).symm
  rw [hpart]
  refine Finset.sum_congr rfl fun ω hω ↦ ?_
  rw [Finset.mem_filter] at hω
  obtain ⟨f₀, rfl⟩ := Quotient.exists_rep ω
  change (∑ f ∈ (Finset.univ.filter fun f : Fin q → α ↦ P f ∧ orbLen f = t).filter
      (fun f ↦ Quotient.mk rel f = Quotient.mk rel f₀), W f) = (t : ℤ) * W f₀
  have hfilter_eq :
      ((Finset.univ.filter fun f : Fin q → α ↦ P f ∧ orbLen f = t).filter
        fun f ↦ Quotient.mk rel f = Quotient.mk rel f₀) =
      Finset.univ.filter fun f : Fin q → α ↦ f ∈ AddAction.orbit (Fin q) f₀ := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, hmk⟩ ↦ Quotient.exact hmk, fun hmem ↦ ?_⟩
    have hmk : Quotient.mk rel f = Quotient.mk rel f₀ := Quotient.sound hmem
    obtain ⟨r, rfl⟩ := hmem
    exact ⟨⟨(hP r f₀).mpr hω.2.1, (horb_vadd r f₀).trans hω.2.2⟩, hmk⟩
  rw [hfilter_eq]
  have hconst : ∀ f ∈ Finset.univ.filter (fun f : Fin q → α ↦ f ∈ AddAction.orbit (Fin q) f₀),
      W f = W f₀ := by
    intro f hf
    rw [Finset.mem_filter] at hf
    obtain ⟨r, rfl⟩ := hf.2
    exact hW r f₀
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  let _ : Fintype (AddAction.orbit (Fin q) f₀) := Fintype.ofFinite _
  have hcard_bij :
      (Finset.univ.filter fun f : Fin q → α ↦ f ∈ AddAction.orbit (Fin q) f₀).card =
        Fintype.card (AddAction.orbit (Fin q) f₀) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun f hf ↦ ⟨f, (Finset.mem_filter.mp hf).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun y _ ↦ ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, Subtype.ext rfl⟩)
  rw [hcard_bij, ← Nat.card_eq_fintype_card]
  exact congrArg Nat.cast hω.2.2

end PeriodicHelpers

/-! ### 2. Proof of Theorem 2 and Nilpotent Specializations -/

section Theorem2

/-- Prime-power-exponent formulation of **Theorem 2 (``, Equation `(2)`)**: for any
group `G`, `u : MonoidAlgebra ℤ G`, prime `p`, positive integer `q = q' * m` with `m = p ^ a` and
`¬ p ∣ q'`, and `s : G`:
`ν_s(u ^ q) ≡ ∑_{t ∣ q'} ∑_{r ∣ t} μ(r) * (∑_{x^G, ∃ y : y^(qr/t) = x^m ~ s} ν_x(u ^ q')) (mod p)`.
-/
theorem theorem2_of_pow_eq {G : Type*} [Group G] (u : MonoidAlgebra ℤ G)
    {p q q' m a : ℕ} (hp : p.Prime) (hq : 0 < q) (hqm : q = q' * m)
    (hm : m = p ^ a) (hq' : ¬ p ∣ q') (s : G) :
    Int.ModEq p (MonoidAlgebra.partialAugmentation s (u ^ q))
      (∑ t ∈ q'.divisors, ∑ r ∈ t.divisors,
        ArithmeticFunction.moebius r *
          conjClassSumWhere (hasRootPowConj s (q * r / t) m) (u ^ q')) := by
  classical
  have : NeZero q := ⟨hq.ne'⟩
  have : Fact p.Prime := ⟨hp⟩
  have hq'_pos : 0 < q' := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hqm; omega
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hqm; omega
  let S := u.coeff.support
  let P_s (f : Fin q → S) : Prop := IsConj (tupleProd fun j ↦ (f j : G)) s
  let orbLen (f : Fin q → S) : ℕ := Nat.card (AddAction.orbit (Fin q) f)
  let pref (f : Fin q → S) : Fin q' → S := fun j ↦
    f ⟨j.1, Nat.lt_of_lt_of_le j.2 (hqm ▸ Nat.le_mul_of_pos_right q' hm_pos)⟩
  -- Step 1 (`Eq::4`): Express `ν_s(u ^ q)` over `q`-tuples and partition by orbit length `t ∣ q`.
  have h_lhs_tuples : MonoidAlgebra.partialAugmentation s (u ^ q) =
      ∑ f : Fin q → S with P_s f, ∏ j : Fin q, u.coeff (f j : G) := by
    rw [← conjClassSumWhere_eq_partialAugmentation,
      conjClassSumWhere_pow_eq_sum_tuples (fun _ _ hxy ↦ ⟨hxy.symm.trans, hxy.trans⟩)]
  have hPs_vadd : ∀ (r : Fin q) (f : Fin q → S), P_s (r +ᵥ f) ↔ P_s f := by
    intro r f
    dsimp only [P_s]
    have hconj : IsConj (tupleProd fun j : Fin q ↦ (((r +ᵥ f) j : S) : G))
        (tupleProd fun j : Fin q ↦ (f j : G)) := by
      simpa only [cyclicShiftAction_vadd] using isConj_tupleProd_add r (fun j ↦ (f j : G))
    exact ⟨hconj.symm.trans, hconj.trans⟩
  have hW_vadd : ∀ (r : Fin q) (f : Fin q → S),
      (∏ j : Fin q, u.coeff (((r +ᵥ f) j : S) : G)) = ∏ j : Fin q, u.coeff (f j : G) := by
    intro r f
    exact Fintype.prod_bijective (fun j : Fin q ↦ j + r) (Equiv.addRight r).bijective _ _
      fun j ↦ by simp only [cyclicShiftAction_vadd]
  let f₂ : ℕ → ℤ := fun t ↦
    ∑ f : Fin q → S with P_s f ∧ orbLen f = t, ∏ j : Fin q', u.coeff (pref f j : G)
  let f₁ : ℕ → ℤ := fun t ↦
    ∑ f : Fin q → S with P_s f ∧ orbLen f ∣ t, ∏ j : Fin q', u.coeff (pref f j : G)
  -- Step 2 (`Eq::5`): Drop orbits with `p ∣ t` and reduce `m`-th powers in `ZMod p`.
  have h_zmod_q' : Int.cast (R := ZMod p) (MonoidAlgebra.partialAugmentation s (u ^ q)) =
      ∑ t ∈ q'.divisors, Int.cast (R := ZMod p) (f₂ t) := by
    rw [h_lhs_tuples]
    have hpart_q : (∑ f : Fin q → S with P_s f, ∏ j : Fin q, u.coeff (f j : G)) =
        ∑ t ∈ q.divisors,
          ∑ f : Fin q → S with P_s f ∧ orbLen f = t, ∏ j : Fin q, u.coeff (f j : G) := by
      have hmaps : ∀ f ∈ Finset.univ.filter P_s, orbLen f ∈ q.divisors :=
        fun f _ ↦ Nat.mem_divisors.mpr ⟨orbit_card_dvd_of_fin f, hq.ne'⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hpart_q, Int.cast_sum]
    have hdrop_p : (∑ t ∈ q.divisors,
        Int.cast (R := ZMod p)
          (∑ f : Fin q → S with P_s f ∧ orbLen f = t, ∏ j : Fin q, u.coeff (f j : G))) =
        ∑ t ∈ q.divisors with ¬ p ∣ t,
          Int.cast (R := ZMod p)
            (∑ f : Fin q → S with P_s f ∧ orbLen f = t, ∏ j : Fin q, u.coeff (f j : G)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun t ht hnot ↦ ?_
      have hp_dvd_t : p ∣ t := by
        by_contra hp_ndvd
        exact hnot (Finset.mem_filter.mpr ⟨ht, hp_ndvd⟩)
      obtain ⟨k, rfl⟩ := hp_dvd_t
      obtain ⟨z, hz⟩ := orbit_sum_eq_mul_card
        (W := fun f : Fin q → S ↦ ∏ j : Fin q, u.coeff (f j : G)) hPs_vadd hW_vadd (p * k)
      change Int.cast (R := ZMod p)
        (∑ f : Fin q → S with P_s f ∧ Nat.card (AddAction.orbit (Fin q) f) = p * k,
          ∏ j : Fin q, u.coeff (f j : G)) = 0
      rw [hz]
      push_cast
      simp
    have hdiv_eq : ({t ∈ q.divisors | ¬ p ∣ t}) = q'.divisors := by
      ext t
      simp only [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨fun ⟨⟨htq, _⟩, hp_ndvd⟩ ↦ ?_, fun ⟨htq', _⟩ ↦ ?_⟩
      · have hcop : Nat.Coprime t m :=
          hm ▸ (hp.coprime_iff_not_dvd.mpr hp_ndvd).symm.pow_right a
        exact ⟨hcop.dvd_of_dvd_mul_right (hqm ▸ htq), hq'_pos.ne'⟩
      · exact ⟨⟨dvd_trans htq' ⟨m, hqm⟩, hq.ne'⟩, fun hpt ↦ hq' (dvd_trans hpt htq')⟩
    rw [hdrop_p, hdiv_eq]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    dsimp only [f₂]
    rw [Int.cast_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    rw [Finset.mem_filter] at hf
    have hper : ∀ i : Fin q, f (i + Fin.ofNat q q') = f i :=
      (orbit_card_dvd_iff_periodic f ⟨m, hqm⟩).mp
        (by dsimp only [orbLen] at hf; rw [hf.2.2]; exact Nat.dvd_of_mem_divisors ht)
    have hpow_zmod : ∀ x : ZMod p, x ^ m = x := fun x ↦ by
      rw [hm]; exact pow_prime_pow_eq_self_zmod x a
    rw [prod_eq_pow_of_periodic hq'_pos hm_pos hqm (fun x : S ↦ u.coeff (x : G)) hper,
      Int.cast_pow, hpow_zmod]
  -- Step 3 (`Eq::6`): Möbius inversion on `q'.divisors` and bijection with `q'`-tuples.
  have hf₁_eq : ∀ t ∈ q'.divisors, f₁ t = ∑ r ∈ t.divisors, f₂ r := by
    intro t ht
    have ht_ne : t ≠ 0 := (Nat.pos_of_mem_divisors ht).ne'
    dsimp only [f₁, f₂]
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Nat.mem_divisors]
      exact ⟨fun ⟨hPs, hdiv⟩ ↦ ⟨orbLen f, ⟨hdiv, ht_ne⟩, hPs, rfl⟩,
        fun ⟨_, ⟨hrt, _⟩, hPs, horb⟩ ↦ ⟨hPs, horb ▸ hrt⟩⟩
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro f hf₁ hf₂
      rw [Finset.mem_filter] at hf₁ hf₂
      exact hne (hf₁.2.2.symm.trans hf₂.2.2)
  have h_sum_f₂ : (∑ t ∈ q'.divisors, f₂ t) = f₁ q' := by
    rw [Finset.sum_congr rfl fun t ht ↦ moebius_inversion_divisors hf₁_eq ht]
    exact sum_divisors_sum_divisors_moebius_mul hq'_pos f₁
  have hf₁_q' : f₁ q' = conjClassSumWhere (fun x ↦ IsConj (x ^ m) s) (u ^ q') := by
    rw [conjClassSumWhere_pow_eq_sum_tuples
      (fun x y hxy ↦ ⟨(hxy.pow m).symm.trans, (hxy.pow m).trans⟩)]
    dsimp only [f₁]
    let extend : (Fin q' → S) → (Fin q → S) := fun h i ↦ h ⟨i.1 % q', Nat.mod_lt i.1 hq'_pos⟩
    have hextend_prod : ∀ h : Fin q' → S,
        (tupleProd fun j : Fin q ↦ (extend h j : G)) =
          (tupleProd fun j : Fin q' ↦ (h j : G)) ^ m := by
      intro h
      let h_base : Fin q' → G := fun j ↦ (h j : G)
      let h_cast : Fin (q' * m) → G := fun i ↦ (extend h (Fin.cast hqm.symm i) : G)
      have h1 : (tupleProd fun j : Fin q ↦ (extend h j : G)) = tupleProd h_cast := by
        rw [tupleProd_def, tupleProd_def]
        exact congrArg List.prod (List.ext_getElem (by simp [hqm]) fun n hn₁ hn₂ ↦ by simp [h_cast])
      rw [h1]
      exact tupleProd_eq_pow_of_periodic hq'_pos h_base m h_cast fun i ↦ by
        dsimp only [h_cast, h_base, extend]
        rfl
    have heq_ext : ∀ {f : Fin q → S}, orbLen f ∣ q' → f = extend (pref f) := by
      intro f hdvd
      have hper : ∀ i : Fin q, f (i + Fin.ofNat q q') = f i :=
        (orbit_card_dvd_iff_periodic f ⟨m, hqm⟩).mp hdvd
      funext i
      exact periodic_mod_eq hq'_pos ⟨m, hqm⟩ hper i
    refine Finset.sum_bij (fun f _ ↦ pref f)
      (fun f hf ↦ ?_)
      (fun f₁' hf₁' f₂' hf₂' heq ↦ ?_)
      (fun h hh ↦ ?_)
      (fun _ _ ↦ rfl)
    · rw [Finset.mem_filter] at hf ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hextend_prod (pref f), ← heq_ext hf.2.2]
      exact hf.2.1
    · rw [Finset.mem_filter] at hf₁' hf₂'
      rw [heq_ext hf₁'.2.2, heq_ext hf₂'.2.2, heq]
    · rw [Finset.mem_filter] at hh
      have hper_ext : ∀ i : Fin q, extend h (i + Fin.ofNat q q') = extend h i := by
        intro i
        dsimp only [extend]
        congr 1; ext
        simp only [Fin.val_add, Fin.val_ofNat]
        rw [Nat.mod_mod_of_dvd _ ⟨m, hqm⟩, Nat.add_mod, Nat.mod_mod_of_dvd q' ⟨m, hqm⟩,
          Nat.mod_self, add_zero, Nat.mod_mod]
      have horb_ext : orbLen (extend h) ∣ q' :=
        (orbit_card_dvd_iff_periodic (extend h) ⟨m, hqm⟩).mpr hper_ext
      have hpref_ext : pref (extend h) = h := by
        funext j
        dsimp only [pref, extend]
        congr 1; ext
        exact Nat.mod_eq_of_lt j.2
      refine ⟨extend h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, horb_ext⟩, hpref_ext⟩
      dsimp only [P_s]
      rw [hextend_prod]
      exact hh.2
  -- Step 4: Combine with double-divisor Möbius telescoping in `ZMod p`.
  have hrhs := sum_divisors_moebius_conjClassSumWhere_eq (u ^ q') hq'_pos hqm s
  rw [← ZMod.intCast_eq_intCast_iff]
  exact h_zmod_q'.trans (by rw [← Int.cast_sum, h_sum_f₂, hf₁_q', hrhs])

/-- **Theorem 2 (``, Equation `(2)`)**: for any (possibly infinite) group `G`,
`u : MonoidAlgebra ℤ G`, prime `p`, positive integer `q = q' * m` such that `m = ordProj[p] q` is
the `p`-part of `q` and `¬ p ∣ q'`, and `s : G`:
`ν_s(u ^ q) ≡ ∑_{t ∣ q'} ∑_{r ∣ t} μ(r) * (∑_{x^G, ∃ y : y^(qr/t) = x^m ~ s} ν_x(u ^ q')) (mod p)`.
-/
theorem theorem2 {G : Type*} [Group G] (u : MonoidAlgebra ℤ G)
    {p q q' m : ℕ} (hp : p.Prime) (hq : 0 < q) (hqm : q = q' * m)
    (hm : m = ordProj[p] q) (hq' : ¬ p ∣ q') (s : G) :
    Int.ModEq p (MonoidAlgebra.partialAugmentation s (u ^ q))
      (∑ t ∈ q'.divisors, ∑ r ∈ t.divisors,
        ArithmeticFunction.moebius r *
          conjClassSumWhere (hasRootPowConj s (q * r / t) m) (u ^ q')) :=
  theorem2_of_pow_eq u hp hq hqm hm hq' s

/-- **Vanishing-power specialization of Theorem 2 (`u ^ q = 0`)**: whenever `u ^ q = 0` under the
hypotheses of `theorem2`, the double divisor sum on `u ^ q'` is divisible by `p`. -/
theorem theorem2_of_pow_eq_zero {G : Type*} [Group G] (u : MonoidAlgebra ℤ G)
    {p q q' m : ℕ} (hp : p.Prime) (hq : 0 < q) (hqm : q = q' * m)
    (hm : m = ordProj[p] q) (hq' : ¬ p ∣ q') (huq : u ^ q = 0) (s : G) :
    Int.ModEq p 0
      (∑ t ∈ q'.divisors, ∑ r ∈ t.divisors,
        ArithmeticFunction.moebius r *
          conjClassSumWhere (hasRootPowConj s (q * r / t) m) (u ^ q')) := by
  have hthm := theorem2 u hp hq hqm hm hq' s
  rwa [huq, MonoidAlgebra.partialAugmentation_zero] at hthm

/-- **Nilpotent specialization of Theorem 2** (Section 1, line 130): if `u : MonoidAlgebra ℤ G`
is nilpotent with nilpotency index `nilpotencyClass u` strictly larger than `q'` and at most `q`,
then `u ^ q'` is nonzero while the double divisor sum on the right-hand side of `theorem2` is
divisible by `p`. -/
theorem theorem2_nilpotent {G : Type*} [Group G] (u : MonoidAlgebra ℤ G)
    {p q q' m : ℕ} (hp : p.Prime) (hq : 0 < q) (hqm : q = q' * m)
    (hm : m = ordProj[p] q) (hq' : ¬ p ∣ q')
    (hnil : IsNilpotent u) (hgt : q' < nilpotencyClass u) (hle : nilpotencyClass u ≤ q) (s : G) :
    u ^ q' ≠ 0 ∧
      Int.ModEq p 0
        (∑ t ∈ q'.divisors, ∑ r ∈ t.divisors,
          ArithmeticFunction.moebius r *
            conjClassSumWhere (hasRootPowConj s (q * r / t) m) (u ^ q')) := by
  have huq'_ne : u ^ q' ≠ 0 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_sub_one_of_lt hgt)
    intro h0
    have hpred : u ^ (nilpotencyClass u - 1) ≠ 0 := pow_pred_nilpotencyClass hnil
    rw [hd, pow_add, h0, zero_mul] at hpred
    exact hpred rfl
  obtain ⟨d', hd'⟩ := Nat.exists_eq_add_of_le hle
  have huq : u ^ q = 0 := by
    rw [hd', pow_add, pow_nilpotencyClass hnil, zero_mul]
  exact ⟨huq'_ne, theorem2_of_pow_eq_zero u hp hq hqm hm hq' huq s⟩

end Theorem2

/-! ### 3. Non-Abelian `S₃` Nilpotent Witness -/

section Witness

/-- Explicit nonzero square-zero element `(1 + (0 1)) * (0 2) * (1 - (0 1))` in the integral group
ring `MonoidAlgebra ℤ (Equiv.Perm (Fin 3))` of the non-abelian symmetric group `S₃`. -/
noncomputable def permFinThreeNilpotent : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)) :=
  (1 + single (Equiv.swap (0 : Fin 3) 1) 1) *
    single (Equiv.swap (0 : Fin 3) 2) 1 *
    (1 - single (Equiv.swap (0 : Fin 3) 1) 1)

/-- Explicit definition of `permFinThreeNilpotent`. -/
theorem permFinThreeNilpotent_def :
    permFinThreeNilpotent =
      (1 + single (Equiv.swap (0 : Fin 3) 1) (1 : ℤ)) *
        single (Equiv.swap (0 : Fin 3) 2) 1 *
        (1 - single (Equiv.swap (0 : Fin 3) 1) 1) := by
  rfl

/-- Intended-domain witness on non-abelian `Equiv.Perm (Fin 3)`: `permFinThreeNilpotent` is
nilpotent of nilpotency index `2` (`permFinThreeNilpotent ≠ 0` and
`permFinThreeNilpotent ^ 2 = 0`), and satisfies the `p = 2`, `q' = 1`, `m = 2`, `q = 2` nilpotent
congruence of `theorem2_nilpotent` for every `s ∈ S₃`. -/
theorem permFinThreeNilpotent_witness (s : Equiv.Perm (Fin 3)) :
    permFinThreeNilpotent ≠ 0 ∧
      IsNilpotent permFinThreeNilpotent ∧
      nilpotencyClass permFinThreeNilpotent = 2 ∧
      Int.ModEq (2 : ℕ) 0
        (∑ t ∈ (1 : ℕ).divisors, ∑ r ∈ t.divisors,
          ArithmeticFunction.moebius r *
            conjClassSumWhere (hasRootPowConj s (2 * r / t) 2) permFinThreeNilpotent) := by
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have hτ_sq : τ * τ = 1 := Equiv.swap_mul_self 0 1
  have hann :
      (1 - single τ (1 : ℤ)) * (1 + single τ (1 : ℤ)) = 0 := by
    rw [sub_mul, one_mul, mul_add, mul_one, single_mul_single, hτ_sq, mul_one, ← one_def]
    abel
  have hsq : permFinThreeNilpotent ^ 2 = 0 := by
    rw [sq, permFinThreeNilpotent_def]
    calc
      (1 + single τ (1 : ℤ)) * single σ 1 * (1 - single τ 1) *
          ((1 + single τ 1) * single σ 1 * (1 - single τ 1))
          = (1 + single τ (1 : ℤ)) * single σ 1 *
              ((1 - single τ 1) * (1 + single τ 1)) * single σ 1 * (1 - single τ 1) := by
        simp only [mul_assoc]
      _ = 0 := by
        rw [hann, mul_zero, zero_mul, zero_mul]
  have hne : permFinThreeNilpotent ≠ 0 := by
    have hexpand : permFinThreeNilpotent =
        single σ (1 : ℤ) - single (σ * τ) 1 + single (τ * σ) 1 - single (τ * σ * τ) 1 := by
      rw [permFinThreeNilpotent_def, add_mul, one_mul, single_mul_single, one_mul,
        mul_sub, mul_one, add_mul, single_mul_single, single_mul_single, mul_one]
      abel
    have h1 : σ * τ ≠ σ := by decide
    have h2 : τ * σ ≠ σ := by decide
    have h3 : τ * σ * τ ≠ σ := by decide
    intro h0
    have hc : permFinThreeNilpotent.coeff σ = 0 := by rw [h0]; rfl
    rw [hexpand] at hc
    simp [h1.symm, h2.symm, h3.symm] at hc
  have hnil : IsNilpotent permFinThreeNilpotent := ⟨2, hsq⟩
  have hclass : nilpotencyClass permFinThreeNilpotent = 2 :=
    nilpotencyClass_eq_succ_iff.mpr ⟨hsq, by simpa using hne⟩
  have hord : (2 : ℕ) = ordProj[2] 2 := by
    simpa using (Nat.ordProj_self_pow (p := 2) (k := 1) Nat.prime_two).symm
  refine ⟨hne, hnil, hclass, ?_⟩
  simpa only [pow_one] using
    (theorem2_nilpotent permFinThreeNilpotent Nat.prime_two (by decide : 0 < 2)
      (by rfl : 2 = 1 * 2) hord (by decide : ¬ 2 ∣ 1) hnil
      (by omega : 1 < nilpotencyClass permFinThreeNilpotent)
      (by omega : nilpotencyClass permFinThreeNilpotent ≤ 2) s).2

end Witness

end Papers.arxiv_2108_06977
