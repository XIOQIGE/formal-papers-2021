module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph L. Childress, "Recursive Prime
   Factorizations: Dyck Words as Numbers", arXiv:2102.02777 (v4),
   https://arxiv.org/abs/2102.02777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Transcendental.ExponentialMatrix.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.AlgebraicClosure

import PaperLib.NumberTheory.Transcendental.ExponentialMatrix.Schanuel
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import TauCeti.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Stratified Schanuel Tower Engine

Transcendence-degree, algebraic-closure, and inductive Schanuel-tower machinery used to establish
the conditional superrational theorems in `Papers/arxiv-2102.02777/SuperrationalSchanuel.lean`,
under an explicit `(hS : Complex.SchanuelConjecture)` hypothesis and standard Lean axioms.

## Main declarations

* `eq_zero_of_sum_mul_eq_zero_of_algebraicIndependent`: vanishing of coefficients algebraic over
  `ℚ(y)` in a linear relation among `x` when `Sum.elim x y` is algebraically independent over `ℚ`.
* `exists_common_den_mul`, `mem_span_insert_one_iff`, `rpow_pow_den_eq`,
  `prod_step_mem_algebraicClosure`: rational denominator clearing and algebraicity of prime-power
  products with exponents in `span ℚ (insert 1 B)`.
* `schanuel_tower_ind`: inductive Schanuel algebraic-independence tower for finite prime sets and
  stratified exponential-product value sets.
-/

public section

namespace Papers.arxiv_2102_02777

open scoped Cardinal

/-! ### Transcendence-degree and algebraic-closure helpers -/

private lemma trdeg_le_of_le_algebraicClosure {K L : IntermediateField ℚ ℂ}
    (h : K ≤ (algebraicClosure L ℂ).restrictScalars ℚ) :
    Algebra.trdeg ℚ K ≤ Algebra.trdeg ℚ L := by
  let M : IntermediateField ℚ ℂ := (algebraicClosure L ℂ).restrictScalars ℚ
  have hinc := trdeg_le_of_injective (IntermediateField.inclusion h)
    (IntermediateField.inclusion h).injective
  have hML : Algebra.trdeg ℚ M = Algebra.trdeg ℚ L := by
    change Algebra.trdeg ℚ (algebraicClosure L ℂ) = Algebra.trdeg ℚ L
    rw [← trdeg_add_eq ℚ L (A := algebraicClosure L ℂ),
      trdeg_eq_zero (R := L) (A := algebraicClosure L ℂ), add_zero]
  exact hinc.trans_eq hML

private lemma isAlgebraic_adjoin_of_subset_image {S : Set ℂ}
    {T : Set (IntermediateField.adjoin ℚ S)} (hS : S ⊆ Subtype.val '' T) :
    Algebra.IsAlgebraic (Algebra.adjoin ℚ T) (IntermediateField.adjoin ℚ S) := by
  let K := IntermediateField.adjoin ℚ S
  let K₀ : IntermediateField ℚ K := IntermediateField.adjoin ℚ T
  have hK₀ : K₀ = ⊤ := by
    rw [eq_top_iff]
    have hKL : K ≤ K₀.map K.val := IntermediateField.adjoin_le_iff.mpr fun x hx ↦ by
      rcases hS hx with ⟨y, hyT, rfl⟩
      exact ⟨y, IntermediateField.subset_adjoin ℚ T hyT, rfl⟩
    intro z _; rcases hKL z.2 with ⟨w, hw, hw_eq⟩; exact Subtype.val_injective hw_eq ▸ hw
  have : Algebra.IsAlgebraic K₀ K :=
    ⟨fun z ↦ isAlgebraic_algebraMap (⟨z, hK₀ ▸ IntermediateField.mem_top⟩ : K₀)⟩
  have htr : Algebra.trdeg (Algebra.adjoin ℚ T) K = 0 := by
    open scoped IntermediateField.algebraAdjoinAdjoin in
    rw [← TauCeti.trdeg_eq_of_isAlgebraic_base (R := Algebra.adjoin ℚ T) (S := K₀) (A := K)]
    exact trdeg_eq_zero
  exact trdeg_eq_zero_iff.mp htr

private lemma trdeg_adjoin_le_cardinalMk (S : Set ℂ) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S) ≤ #S := by
  let K := IntermediateField.adjoin ℚ S
  let S' : Set K := Set.range fun x : S ↦ (⟨x.1, IntermediateField.subset_adjoin ℚ S x.2⟩ : K)
  let _ : Algebra.IsAlgebraic (Algebra.adjoin ℚ S') K :=
    isAlgebraic_adjoin_of_subset_image fun x hx ↦
      ⟨⟨x, IntermediateField.subset_adjoin ℚ S hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk ℚ S').trans Cardinal.mk_range_le

private lemma algebraicIndependent_of_card_le_trdeg_adjoin {ι : Type} [Fintype ι] {x : ι → ℂ}
    (hle : (Fintype.card ι : Cardinal) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range x))) :
    AlgebraicIndependent ℚ x := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let y : Fin (Fintype.card ι) → ℂ := x ∘ e.symm
  let K := IntermediateField.adjoin ℚ (Set.range x)
  let yK : Fin (Fintype.card ι) → K :=
    fun i ↦ ⟨y i, IntermediateField.subset_adjoin ℚ (Set.range x) ⟨e.symm i, rfl⟩⟩
  let _ : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range yK)) K :=
    isAlgebraic_adjoin_of_subset_image <| by
      rintro _ ⟨i, rfl⟩; exact ⟨yK (e i), ⟨e i, rfl⟩, by simp [yK, y]⟩
  have hcard : Cardinal.lift #(Fin (Fintype.card ι)) ≤ Cardinal.lift.{0} (Algebra.trdeg ℚ K) := by
    rw [Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_uzero]; exact hle
  have hy_ind : AlgebraicIndependent ℚ y :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite ℚ yK hcard).1.map'
      (f := K.val) Subtype.val_injective
  rw [show x = y ∘ e by ext i; simp [y]]; exact hy_ind.comp e e.injective

private lemma mem_algebraicClosure_of_le {K L : IntermediateField ℚ ℂ}
    (hKL : K ≤ (algebraicClosure L ℂ).restrictScalars ℚ) {x : ℂ}
    (hx : x ∈ algebraicClosure K ℂ) : x ∈ algebraicClosure L ℂ := by
  let M : IntermediateField L ℂ := algebraicClosure L ℂ
  let f : K →+* M :=
    { toFun := fun k ↦ ⟨k.1, hKL k.2⟩, map_one' := Subtype.ext rfl,
      map_mul' := fun _ _ ↦ Subtype.ext rfl, map_zero' := Subtype.ext rfl,
      map_add' := fun _ _ ↦ Subtype.ext rfl }
  have hf_inj : Function.Injective f := fun _ _ h ↦
    Subtype.ext (congrArg (fun x : M ↦ (x : ℂ)) h)
  rcases mem_algebraicClosure_iff.mp hx with ⟨p, hp0, hpeval⟩
  have hxM : IsAlgebraic M x :=
    ⟨p.map f, (Polynomial.map_ne_zero_iff hf_inj).mpr hp0,
      by rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact hpeval⟩
  rw [mem_algebraicClosure_iff]
  exact not_not.mp ((Algebra.IsAlgebraic.transcendental_iff (R := L) (S := M)).not.mpr
    fun ht ↦ ht hxM)

private lemma algebraicClosure_mono {K L : IntermediateField ℚ ℂ} (hKL : K ≤ L) {x : ℂ}
    (hx : x ∈ algebraicClosure K ℂ) : x ∈ algebraicClosure L ℂ :=
  mem_algebraicClosure_of_le
    (fun z hz ↦ mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap (⟨z, hKL hz⟩ : L))) hx

/-- If `Sum.elim x y` is algebraically independent over `ℚ` and `a i` lies in the algebraic
closure of `ℚ(range y)` for every `i`, then `∑ i, a i * x i = 0` forces `a i = 0` for all `i`. -/
theorem eq_zero_of_sum_mul_eq_zero_of_algebraicIndependent
    {ι κ : Type} [Fintype ι] [Finite κ] {x : ι → ℂ} {y : κ → ℂ}
    (hind : AlgebraicIndependent ℚ (Sum.elim x y)) {a : ι → ℂ}
    (ha : ∀ i, a i ∈ algebraicClosure (IntermediateField.adjoin ℚ (Set.range y)) ℂ)
    (hsum : ∑ i : ι, a i * x i = 0) : ∀ i, a i = 0 := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  intro i₀; by_contra hai₀
  let S' : Set ℂ := Set.range (fun i : {i : ι // i ≠ i₀} ↦ x i.1) ∪ Set.range y
  let M : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ S'
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range (Sum.elim x y))
  have hLM : IntermediateField.adjoin ℚ (Set.range y) ≤ M :=
    IntermediateField.adjoin_le_iff.mpr fun _ h ↦
      IntermediateField.subset_adjoin ℚ S' (Or.inr h)
  have haM : ∀ i, a i ∈ algebraicClosure M ℂ := fun i ↦ algebraicClosure_mono hLM (ha i)
  have hx_ne : ∀ i : ι, i ≠ i₀ → x i ∈ algebraicClosure M ℂ := fun i hi ↦
    mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap
      (⟨x i, IntermediateField.subset_adjoin ℚ S' (Or.inl ⟨⟨i, hi⟩, rfl⟩)⟩ : M))
  have hx_i₀ : x i₀ ∈ algebraicClosure M ℂ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hsum
    have hsplit : a i₀ * x i₀ = - ∑ i ∈ Finset.univ.erase i₀, a i * x i :=
      eq_neg_of_add_eq_zero_left hsum
    have heq : x i₀ = - ∑ i ∈ Finset.univ.erase i₀, (a i / a i₀) * x i := by
      rw [← mul_div_cancel_left₀ (x i₀) hai₀, hsplit, neg_div, div_eq_mul_inv, Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [heq]; exact neg_mem (sum_mem fun i hi ↦
      mul_mem (div_mem (haM i) (haM i₀)) (hx_ne i (Finset.ne_of_mem_erase hi)))
  have hK_le : K ≤ (algebraicClosure M ℂ).restrictScalars ℚ := by
    rw [IntermediateField.adjoin_le_iff]; rintro _ ⟨s, rfl⟩
    cases s with
    | inl i =>
      by_cases hi : i = i₀
      · exact hi ▸ hx_i₀
      · exact hx_ne i hi
    | inr j => exact mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap
        (⟨y j, IntermediateField.subset_adjoin ℚ S' (Or.inr ⟨j, rfl⟩)⟩ : M))
  have htrM : Algebra.trdeg ℚ M ≤ (Fintype.card {i : ι // i ≠ i₀} + Fintype.card κ : Cardinal) :=
    (trdeg_adjoin_le_cardinalMk S').trans <| (Cardinal.mk_union_le _ _).trans <|
      (add_le_add Cardinal.mk_range_le Cardinal.mk_range_le).trans_eq
        (by rw [Cardinal.mk_fintype, Cardinal.mk_fintype])
  let xyK : ι ⊕ κ → K :=
    fun s ↦ ⟨Sum.elim x y s, IntermediateField.subset_adjoin ℚ _ ⟨s, rfl⟩⟩
  have hcomp_eval : K.val.comp (MvPolynomial.aeval xyK) = MvPolynomial.aeval (Sum.elim x y) := by
    ext s; simp [xyK]
  have hxyK : AlgebraicIndependent ℚ xyK := algebraicIndependent_iff.mpr fun p hp ↦
    algebraicIndependent_iff.mp hind p (by
      have hmap := congrArg K.val hp
      rw [map_zero] at hmap
      simpa [← hcomp_eval] using hmap)
  have hcard_le : (Fintype.card (ι ⊕ κ) : Cardinal) ≤ Algebra.trdeg ℚ K := by
    simpa [Cardinal.mk_fintype] using hxyK.cardinalMk_le_trdeg
  have hle_card : (Fintype.card (ι ⊕ κ) : Cardinal) ≤
      (Fintype.card {i : ι // i ≠ i₀} + Fintype.card κ : Cardinal) :=
    hcard_le.trans ((trdeg_le_of_le_algebraicClosure hK_le).trans htrM)
  rw [← Nat.cast_add, Nat.cast_le, Fintype.card_sum] at hle_card
  have h1 : Fintype.card {i : ι // i ≠ i₀} = Fintype.card ι - 1 := by
    rw [Fintype.card_subtype_compl (fun i : ι ↦ i = i₀)]
    simp [Fintype.card_unique]
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
  omega

private lemma schanuel_trdeg_fintype (hS : Complex.SchanuelConjecture)
    {ι : Type} [Fintype ι] (z : ι → ℂ) (hz : LinearIndependent ℚ z) :
    (Fintype.card ι : Cardinal) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
        (Set.range z ∪ Set.range (fun i ↦ Complex.exp (z i)))) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have htr := (Complex.schanuelConjecture_iff_trdeg.mp hS) (Fintype.card ι) (z ∘ e.symm)
    (hz.comp e.symm e.symm.injective)
  have hr1 : Set.range (z ∘ e.symm) = Set.range z := e.symm.surjective.range_comp z
  have hr2 : Set.range (fun i ↦ Complex.exp ((z ∘ e.symm) i)) =
      Set.range (fun i ↦ Complex.exp (z i)) :=
    e.symm.surjective.range_comp (fun i ↦ Complex.exp (z i))
  rwa [hr1, hr2] at htr

/-- Clears denominators simultaneously for any finite family of rational numbers. -/
theorem exists_common_den_mul {ι : Type} [Finite ι] (q : ι → ℚ) :
    ∃ (D : ℕ) (m : ι → ℤ), 0 < D ∧ ∀ i, (D : ℚ) * q i = m i := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  refine ⟨∏ i : ι, (q i).den,
    fun i ↦ ((∏ j ∈ Finset.univ.erase i, (q j).den : ℕ) : ℤ) * (q i).num,
    Finset.prod_pos fun i _ ↦ (q i).den_pos, fun i ↦ ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]; push_cast
  calc ((q i).den : ℚ) * (∏ j ∈ Finset.univ.erase i, ((q j).den : ℚ)) * q i
    _ = (∏ j ∈ Finset.univ.erase i, ((q j).den : ℚ)) * (q i * (q i).den) := by ring
    _ = (∏ j ∈ Finset.univ.erase i, ((q j).den : ℚ)) * (q i).num := by rw [Rat.mul_den_eq_num]

private lemma finsupp_sum_apply {α β M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → β →₀ M) (b : β) : (∑ x ∈ s, f x) b = ∑ x ∈ s, f x b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

private lemma linearIndependent_rat_log_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    LinearIndependent ℚ (fun p : S ↦ Real.log (p.1 : ℝ)) := by
  refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
  obtain ⟨D, m, hD_pos, hm⟩ := exists_common_den_mul g
  let a : S → ℕ := fun p ↦ (m p).toNat
  let b : S → ℕ := fun p ↦ (-m p).toNat
  have hab (p : S) : (a p : ℤ) - (b p : ℤ) = m p := by dsimp [a, b]; omega
  have hsum_eq :
      ∑ p : S, (a p : ℝ) * Real.log (p.1 : ℝ) = ∑ p : S, (b p : ℝ) * Real.log (p.1 : ℝ) := by
    have hmul := congrArg (fun x : ℝ ↦ (D : ℝ) * x) hg
    simp only [mul_zero, Finset.mul_sum] at hmul
    refine sub_eq_zero.mp ?_
    rw [← Finset.sum_sub_distrib, ← hmul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hR : (a p : ℝ) - (b p : ℝ) = (D : ℝ) * (g p : ℝ) := by
      have h1 : ((a p : ℤ) - (b p : ℤ) : ℝ) = (m p : ℝ) := by exact_mod_cast hab p
      have h2 : ((D : ℚ) * g p : ℝ) = (m p : ℝ) := by exact_mod_cast hm p
      push_cast at h1 h2; linarith
    rw [← sub_mul, hR, Rat.smul_def]; ring
  have hnat_eq : ∏ p : S, p.1 ^ (a p) = ∏ p : S, p.1 ^ (b p) := by
    have h1 := congrArg Real.exp hsum_eq
    rw [Real.exp_sum, Real.exp_sum] at h1
    have ht : ∀ (f : S → ℕ) (p : S),
        Real.exp ((f p : ℝ) * Real.log (p.1 : ℝ)) = (p.1 : ℝ) ^ (f p) := fun f p ↦ by
      rw [mul_comm, ← Real.rpow_def_of_pos (Nat.cast_pos.mpr (hS p.1 p.2).pos), Real.rpow_natCast]
    exact_mod_cast (by simpa only [ht] using h1 :
      ∏ p : S, ((p.1 : ℝ) ^ (a p)) = ∏ p : S, ((p.1 : ℝ) ^ (b p)))
  intro q
  have hfac := congrArg (fun n : ℕ ↦ n.factorization q.1) hnat_eq
  rw [Nat.factorization_prod (fun p _ ↦ pow_ne_zero _ (hS p.1 p.2).ne_zero),
    Nat.factorization_prod (fun p _ ↦ pow_ne_zero _ (hS p.1 p.2).ne_zero),
    finsupp_sum_apply, finsupp_sum_apply] at hfac
  have htf : ∀ (f : S → ℕ) (p : S),
      (p.1 ^ f p).factorization q.1 = if p = q then f q else 0 := fun f p ↦ by
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      (hS p.1 p.2).factorization, Finsupp.single_apply]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq, show p.1 ≠ q.1 from fun h ↦ hpq (Subtype.ext h)]
  simp only [htf, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hfac
  have hm0 : m q = 0 := by have := hab q; omega
  exact (mul_eq_zero.mp (by rw [hm q, hm0, Int.cast_zero])).resolve_left
    (Nat.cast_ne_zero.mpr hD_pos.ne')

/-! ### Basis extraction and stratified Schanuel engine -/

private lemma linearIndependent_insert_finset {s : Finset ℝ} {a : ℝ}
    (hli : LinearIndependent ℚ (Subtype.val : ↥(s : Set ℝ) → ℝ))
    (ha : a ∉ Submodule.span ℚ (s : Set ℝ)) :
    LinearIndependent ℚ (Subtype.val : ↥((insert a s : Finset ℝ) : Set ℝ) → ℝ) := by
  classical
  have has : a ∉ s := fun h ↦ ha (Submodule.subset_span h)
  refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
  let a' : ↥((insert a s : Finset ℝ) : Set ℝ) := ⟨a, Finset.mem_insert_self a s⟩
  have hsum_er : ∑ x ∈ Finset.univ.erase a', c x • x.1 =
      ∑ x : ↥(s : Set ℝ), c ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • x.1 :=
    Finset.sum_bij (fun x hx ↦ ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left
        fun h ↦ Finset.ne_of_mem_erase hx (Subtype.ext h)⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun z : ↥(s : Set ℝ) ↦ z.1) h))
      (fun x _ ↦ ⟨⟨x.1, Finset.mem_insert_of_mem x.2⟩,
        Finset.mem_erase.mpr ⟨fun h ↦ by
          have h1 : x.1 = a := congrArg (fun z : ↥((insert a s : Finset ℝ) : Set ℝ) ↦ z.1) h
          exact has (h1 ▸ x.2),
          Finset.mem_univ _⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a'), hsum_er] at hc
  have hca : c a' = 0 := by
    by_contra hca
    have ha_eq : a =
        ∑ x : ↥(s : Set ℝ), (-(c ⟨x.1, Finset.mem_insert_of_mem x.2⟩ / c a')) • x.1 := by
      have hmul : (c a' : ℝ) * a =
          - ∑ x : ↥(s : Set ℝ), c ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • x.1 :=
        eq_neg_of_add_eq_zero_left (by simpa [a', Rat.smul_def] using hc)
      calc a = ((c a' : ℝ) * a) / (c a' : ℝ) :=
        (mul_div_cancel_left₀ a (Rat.cast_ne_zero.mpr hca)).symm
        _ = (- ∑ x : ↥(s : Set ℝ), c ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • x.1) / (c a' : ℝ) := by
          rw [hmul]
        _ = ∑ x : ↥(s : Set ℝ), (-(c ⟨x.1, Finset.mem_insert_of_mem x.2⟩ / c a')) • x.1 := by
          rw [neg_div, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp only [Rat.smul_def, Rat.cast_neg, Rat.cast_div]; ring
    exact ha (ha_eq ▸ sum_mem fun x _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span x.2))
  rw [hca, zero_smul, zero_add] at hc
  have hzero := Fintype.linearIndependent_iff.mp hli
    (fun x : ↥(s : Set ℝ) ↦ c ⟨x.1, Finset.mem_insert_of_mem x.2⟩) hc
  intro x
  by_cases hxa : x.1 = a
  · exact (Subtype.ext hxa : x = a') ▸ hca
  · exact hzero ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hxa⟩

private lemma exists_rat_basis_over_one (T : Finset ℝ) :
    ∃ B : Finset ℝ, B ⊆ T ∧
      LinearIndependent ℚ (Option.elim · (1 : ℝ) (Subtype.val : B → ℝ)) ∧
      ∀ x ∈ T, x ∈ Submodule.span ℚ (insert (1 : ℝ) (B : Set ℝ)) := by
  classical
  have aux : ∃ s : Finset ℝ, (1 : ℝ) ∈ s ∧ s ⊆ insert 1 T ∧
      LinearIndependent ℚ (Subtype.val : ↥(s : Set ℝ) → ℝ) ∧
      ∀ x ∈ T, x ∈ Submodule.span ℚ (s : Set ℝ) := by
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨{1}, Finset.mem_singleton_self 1, Finset.Subset.refl _, ?_, fun _ h ↦ by simp at h⟩
      refine Fintype.linearIndependent_iff.mpr fun c hc x ↦ ?_
      have huniv : (Finset.univ : Finset ↥(({1} : Finset ℝ) : Set ℝ)) = {x} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ x, fun y _ ↦ Subtype.ext
          ((Finset.mem_singleton.mp y.2).trans (Finset.mem_singleton.mp x.2).symm)⟩
      rw [huniv, Finset.sum_singleton, Rat.smul_def, Finset.mem_singleton.mp x.2, mul_one] at hc
      exact_mod_cast hc
    | @insert a T _ ih =>
      rcases ih with ⟨s, h1s, hsT, hli, hspan⟩
      by_cases ha : a ∈ Submodule.span ℚ (s : Set ℝ)
      · exact ⟨s, h1s, hsT.trans (Finset.insert_subset_insert 1 (Finset.subset_insert a T)), hli,
          fun x hx ↦ (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ ha) (hspan x)⟩
      · refine ⟨insert a s, Finset.mem_insert_of_mem h1s, ?_,
          linearIndependent_insert_finset hli ha, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with hxa | hxs
          · rw [hxa]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self a T)
          · exact Finset.insert_subset_insert 1 (Finset.subset_insert a T) (hsT hxs)
        · intro x hx
          rcases Finset.mem_insert.mp hx with hxa | hxT
          · rw [hxa]; exact Submodule.subset_span (by simp)
          · exact Submodule.span_mono (Finset.coe_subset.mpr (Finset.subset_insert a s))
              (hspan x hxT)
  rcases aux with ⟨s, h1s, hsT, hli, hspan⟩
  let B : Finset ℝ := s.erase 1
  have hins : insert (1 : ℝ) (B : Set ℝ) = (s : Set ℝ) := by
    rw [← Finset.coe_insert, Finset.insert_erase h1s]
  refine ⟨B, fun x hx ↦ (Finset.mem_insert.mp (hsT (Finset.mem_of_mem_erase hx))).resolve_left
      (Finset.ne_of_mem_erase hx), ?_, fun x hx ↦ hins.symm ▸ hspan x hx⟩
  let e : Option B → ↥(s : Set ℝ) :=
    fun o ↦ o.elim ⟨1, h1s⟩ (fun b ↦ ⟨b.1, Finset.mem_of_mem_erase b.2⟩)
  have he_inj : Function.Injective e := by
    rintro (none | ⟨a, ha⟩) (none | ⟨b, hb⟩) h
    · rfl
    · exact absurd (congrArg (fun z : ↥(s : Set ℝ) ↦ z.1) h).symm (Finset.ne_of_mem_erase hb)
    · exact absurd (congrArg (fun z : ↥(s : Set ℝ) ↦ z.1) h) (Finset.ne_of_mem_erase ha)
    · exact congrArg some (Subtype.ext (congrArg (fun z : ↥(s : Set ℝ) ↦ z.1) h))
  rw [show (Option.elim · (1 : ℝ) (Subtype.val : B → ℝ)) =
      (Subtype.val : ↥(s : Set ℝ) → ℝ) ∘ e by ext o; cases o <;> rfl]
  exact hli.comp e he_inj

/-- Explicit coordinate characterization of `Submodule.span ℚ (insert (1 : ℝ) (B : Set ℝ))`. -/
theorem mem_span_insert_one_iff {B : Finset ℝ} {u : ℝ} :
    u ∈ Submodule.span ℚ (insert (1 : ℝ) (B : Set ℝ)) ↔
      ∃ (q₀ : ℚ) (q : B → ℚ), u = (q₀ : ℝ) + ∑ b : B, (q b : ℝ) * b.1 := by
  classical
  have hrg : Set.range (Option.elim · (1 : ℝ) (Subtype.val : B → ℝ)) =
      insert (1 : ℝ) (B : Set ℝ) := by
    ext x; simp only [Set.mem_range, Set.mem_insert_iff, Finset.mem_coe]
    constructor
    · rintro ⟨o, ho⟩
      cases o with
      | none => exact Or.inl ho.symm
      | some b => exact Or.inr (ho ▸ b.2)
    · rintro (rfl | hx)
      · exact ⟨none, rfl⟩
      · exact ⟨some ⟨x, hx⟩, rfl⟩
  rw [← hrg, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c none, fun b ↦ c (some b), by rw [← hc, Fintype.sum_option]; simp [Rat.smul_def]⟩
  · rintro ⟨q₀, q, h⟩
    exact ⟨fun o ↦ o.elim q₀ q, by rw [h, Fintype.sum_option]; simp [Rat.smul_def]⟩

/-- Raising `p ^ (q₀ + ∑ b, q b * b)` to a common denominator `D` yields an integer-exponent
product of `p` and `p ^ b`. -/
theorem rpow_pow_den_eq {p : ℝ} (hp : 0 < p) {B : Finset ℝ} {q₀ : ℚ} {q : B → ℚ}
    {D : ℕ} {m₀ : ℤ} {m : B → ℤ} (hm₀ : (D : ℚ) * q₀ = m₀) (hm : ∀ b, (D : ℚ) * q b = m b) :
    (p ^ ((q₀ : ℝ) + ∑ b : B, (q b : ℝ) * b.1)) ^ D =
      p ^ m₀ * ∏ b : B, (p ^ b.1) ^ (m b) := by
  have hDu : (D : ℝ) * ((q₀ : ℝ) + ∑ b : B, (q b : ℝ) * b.1) =
      (m₀ : ℝ) + ∑ b : B, (m b : ℝ) * b.1 := by
    rw [mul_add, Finset.mul_sum, show (D : ℝ) * (q₀ : ℝ) = (m₀ : ℝ) by exact_mod_cast hm₀]
    congr 1; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← mul_assoc, show (D : ℝ) * (q b : ℝ) = (m b : ℝ) by exact_mod_cast hm b]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le, mul_comm _ (D : ℝ), hDu,
    Real.rpow_add hp, Real.rpow_intCast, Real.rpow_sum_of_pos hp]
  congr 1; exact Finset.prod_congr rfl fun b _ ↦ by
    rw [mul_comm, Real.rpow_mul hp.le, Real.rpow_intCast]

private lemma rpow_mem_algebraicClosure_of_mem_span
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {B : Finset ℝ}
    {p : S} {u : ℝ} (hu : u ∈ Submodule.span ℚ (insert (1 : ℝ) (B : Set ℝ))) :
    (((p.1 : ℝ) ^ u : ℝ) : ℂ) ∈
      algebraicClosure (IntermediateField.adjoin ℚ
        (Set.range (fun pb : S × B ↦ (((pb.1.1 : ℝ) ^ pb.2.1 : ℝ) : ℂ)))) ℂ := by
  classical
  let Y : S × B → ℂ := fun pb ↦ (((pb.1.1 : ℝ) ^ pb.2.1 : ℝ) : ℂ)
  let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range Y)
  rcases mem_span_insert_one_iff.mp hu with ⟨q₀, q, rfl⟩
  obtain ⟨D, m, hD_pos, hm⟩ := exists_common_den_mul (fun o : Option B ↦ o.elim q₀ q)
  have hpowR := rpow_pow_den_eq (Nat.cast_pos.mpr (hS p.1 p.2).pos) (hm none) (fun b ↦ hm (some b))
  rw [mem_algebraicClosure_iff]; refine IsAlgebraic.of_pow hD_pos ?_
  have hpowC : ((((p.1 : ℝ) ^ ((q₀ : ℝ) + ∑ b : B, (q b : ℝ) * b.1) : ℝ) : ℂ)) ^ D =
      ((p.1 : ℂ) ^ m none) * ∏ b : B, (Y (p, b)) ^ (m (some b)) := by
    simpa [Y] using congrArg (fun r : ℝ ↦ (r : ℂ)) hpowR
  rw [hpowC]
  have hmemL : ((p.1 : ℂ) ^ m none) * ∏ b : B, (Y (p, b)) ^ (m (some b)) ∈ L :=
    mul_mem (zpow_mem (by exact_mod_cast L.algebraMap_mem (p.1 : ℚ)) _)
      (prod_mem fun b _ ↦ zpow_mem (IntermediateField.subset_adjoin ℚ (Set.range Y) ⟨(p, b),
        rfl⟩) _)
  exact isAlgebraic_algebraMap (⟨_, hmemL⟩ : L)

/-- A signed prime-power product whose exponents lie in `span ℚ (insert 1 B)` is algebraic over
`ℚ({p ^ b | p ∈ S, b ∈ B})`. -/
theorem prod_step_mem_algebraicClosure {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {B : Finset ℝ} {sgn : ℝ} {u : S → ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (hu : ∀ p : S, u p ∈ Submodule.span ℚ (insert (1 : ℝ) (B : Set ℝ))) :
    ((sgn * ∏ p : S, (p.1 : ℝ) ^ (u p) : ℝ) : ℂ) ∈
      algebraicClosure (IntermediateField.adjoin ℚ
        (Set.range (fun pb : S × B ↦ (((pb.1.1 : ℝ) ^ pb.2.1 : ℝ) : ℂ)))) ℂ := by
  have hsgn_m : (sgn : ℂ) ∈ algebraicClosure (IntermediateField.adjoin ℚ
      (Set.range (fun pb : S × B ↦ (((pb.1.1 : ℝ) ^ pb.2.1 : ℝ) : ℂ)))) ℂ := by
    rcases hsgn with rfl | rfl
    · simp
    · simp
  simpa using mul_mem hsgn_m (prod_mem fun p _ ↦ rpow_mem_algebraicClosure_of_mem_span hS (hu p))

/-- Stratified Schanuel algebraic-independence engine: for a finite set of primes `S` and an
increasing tower of finite real value sets `W k` built iteratively by signed prime-power products,
at each level `k` there is a `ℚ`-linearly independent subset `B ⊆ W k` over `{1}` spanning `W k`
such that `{log p | p ∈ S} ∪ {p ^ b | p ∈ S, b ∈ B}` is algebraically independent over `ℚ`. -/
theorem schanuel_tower_ind (hS : Complex.SchanuelConjecture)
    {S : Finset ℕ} (hS_prime : ∀ p ∈ S, p.Prime)
    (W : ℕ → Finset ℝ) (hW0 : W 0 = ∅) (hW_mono : ∀ k, W k ⊆ W (k + 1))
    (hW_step : ∀ k, ∀ x ∈ W (k + 1),
      ∃ (sgn : ℝ) (u : S → ℝ), (sgn = 1 ∨ sgn = -1) ∧
        (∀ p : S, u p = 0 ∨ u p ∈ W k) ∧ x = sgn * ∏ p : S, (p.1 : ℝ) ^ (u p)) :
    ∀ k : ℕ, ∃ B : Finset ℝ, B ⊆ W k ∧
      LinearIndependent ℚ (Option.elim · (1 : ℝ) (Subtype.val : B → ℝ)) ∧
      (∀ x ∈ W k, x ∈ Submodule.span ℚ (insert (1 : ℝ) (B : Set ℝ))) ∧
      AlgebraicIndependent ℚ
        (Sum.elim (fun p : S ↦ (Real.log (p.1 : ℝ) : ℂ))
          (fun pb : S × B ↦ (((pb.1.1 : ℝ) ^ pb.2.1 : ℝ) : ℂ))) := by
  classical
  intro k; induction k with
  | zero =>
    refine ⟨∅, by simp [hW0], Fintype.linearIndependent_iff.mpr fun c hc o ↦ ?_,
      fun _ hx ↦ by simp [hW0] at hx, ?_⟩
    · cases o with
      | none =>
        rw [Fintype.sum_option] at hc
        have h1 : (c none : ℝ) = 0 := by
          simpa [Option.elim, Rat.smul_def, Finset.univ_eq_empty] using hc
        exact_mod_cast h1
      | some b => exact (Finset.notMem_empty b.1 b.2).elim
    · let z : S → ℂ := fun p ↦ (Real.log (p.1 : ℝ) : ℂ)
      have hz_li : LinearIndependent ℚ z := Fintype.linearIndependent_iff.mpr fun c hc ↦
        Fintype.linearIndependent_iff.mp (linearIndependent_rat_log_primes hS_prime) c
          (Complex.ofReal_injective (by simpa [z, Rat.smul_def] using hc))
      have hadj_le :
          IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (fun p : S ↦ Complex.exp (z p))) ≤
            IntermediateField.adjoin ℚ (Set.range z) := by
        rw [IntermediateField.adjoin_le_iff]; rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
        · exact IntermediateField.subset_adjoin ℚ _ ⟨p, rfl⟩
        · dsimp only
          rw [show Complex.exp (z p) = (p.1 : ℂ) by
            rw [← Complex.ofReal_exp, Real.exp_log (Nat.cast_pos.mpr (hS_prime p.1 p.2).pos)]; simp]
          exact_mod_cast (IntermediateField.adjoin ℚ (Set.range z)).algebraMap_mem (p.1 : ℚ)
      have hind_z : AlgebraicIndependent ℚ z := algebraicIndependent_of_card_le_trdeg_adjoin <|
        (schanuel_trdeg_fintype hS z hz_li).trans (trdeg_le_of_injective
          (IntermediateField.inclusion hadj_le) (IntermediateField.inclusion hadj_le).injective)
      have hcomp :
          Sum.elim z (fun pb : S × (∅ : Finset ℝ) ↦ (((pb.1.1 : ℝ) ^ pb.2.1 : ℝ) : ℂ)) =
            z ∘ (Equiv.sumEmpty S (S × (∅ : Finset ℝ))) := by
        ext s; cases s with
        | inl p => rfl
        | inr pb => exact (Finset.notMem_empty pb.2.1 pb.2.2).elim
      rw [hcomp]
      exact hind_z.comp _ (Equiv.sumEmpty S (S × (∅ : Finset ℝ))).injective
  | succ k ih =>
    rcases ih with ⟨B, hBW, _, hspanB, hindB⟩
    rcases exists_rat_basis_over_one (W (k + 1)) with ⟨B', hB'W, hliB', hspanB'⟩
    let Y : S × B → ℂ := fun pb ↦ (((pb.1.1 : ℝ) ^ pb.2.1 : ℝ) : ℂ)
    let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range Y)
    let Y' : S × B' → ℂ := fun pb ↦ (((pb.1.1 : ℝ) ^ pb.2.1 : ℝ) : ℂ)
    let L' : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range Y')
    have hWk1_alg : ∀ x ∈ W (k + 1), (x : ℂ) ∈ algebraicClosure L ℂ := fun x hx ↦ by
      rcases hW_step k x hx with ⟨sgn, u, hsgn, hu, rfl⟩
      exact prod_step_mem_algebraicClosure hS_prime hsgn
        fun p ↦ (hu p).elim (fun h ↦ h ▸ zero_mem _) (hspanB _)
    have hL_le_L' : L ≤ (algebraicClosure L' ℂ).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr fun _ ⟨⟨p, b⟩, h⟩ ↦ h ▸
        rpow_mem_algebraicClosure_of_mem_span hS_prime (hspanB' b.1 (hW_mono k (hBW b.2)))
    let z : S ⊕ (S × B') → ℂ :=
      Sum.elim (fun p : S ↦ (Real.log (p.1 : ℝ) : ℂ))
        (fun pb : S × B' ↦ (pb.2.1 : ℂ) * (Real.log (pb.1.1 : ℝ) : ℂ))
    have hz_li : LinearIndependent ℚ z := by
      refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
      let a : S → ℂ := fun p ↦
        (c (Sum.inl p) : ℂ) + ∑ b' : B', (c (Sum.inr (p, b')) : ℂ) * (b'.1 : ℂ)
      have ha_alg : ∀ p : S, a p ∈ algebraicClosure L ℂ := fun p ↦
        add_mem (mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap
            (⟨_, L.algebraMap_mem (c (Sum.inl p))⟩ : L)))
          (sum_mem fun b' _ ↦ mul_mem (mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap
            (⟨_, L.algebraMap_mem (c (Sum.inr (p, b')))⟩ : L))) (hWk1_alg b'.1 (hB'W b'.2)))
      have ha_zero := eq_zero_of_sum_mul_eq_zero_of_algebraicIndependent hindB ha_alg <| by
        rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hc; rw [← hc]
        simp only [a, z, Sum.elim_inl, Sum.elim_inr, Rat.smul_def, add_mul, Finset.sum_add_distrib,
          Finset.sum_mul, mul_assoc]
      have hc_zero : ∀ p : S, c (Sum.inl p) = 0 ∧ ∀ b' : B', c (Sum.inr (p, b')) = 0 := fun p ↦ by
        let cp : Option B' → ℚ :=
          fun o ↦ o.elim (c (Sum.inl p)) (fun b' ↦ c (Sum.inr (p, b')))
        have hlin := Fintype.linearIndependent_iff.mp hliB' cp (Complex.ofReal_injective <| by
          rw [Fintype.sum_option]; simpa [cp, a, Rat.smul_def] using ha_zero p)
        exact ⟨hlin none, fun b' ↦ hlin (some b')⟩
      intro s; cases s with | inl p => exact (hc_zero p).1 | inr pb => exact (hc_zero pb.1).2 pb.2
    let K' : IntermediateField ℚ ℂ :=
      IntermediateField.adjoin ℚ (Set.range (Sum.elim (fun p : S ↦ (Real.log (p.1 : ℝ) : ℂ)) Y'))
    have hL'_le_K' : L' ≤ K' := IntermediateField.adjoin_le_iff.mpr fun _ ⟨pb, h⟩ ↦
      h ▸ IntermediateField.subset_adjoin ℚ _ ⟨Sum.inr pb, rfl⟩
    have hadj_le :
        IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (fun i ↦ Complex.exp (z i))) ≤
          (algebraicClosure K' ℂ).restrictScalars ℚ := by
      rw [IntermediateField.adjoin_le_iff]; rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
      · cases s with
        | inl p =>
          exact mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap
            (⟨_, IntermediateField.subset_adjoin ℚ _ ⟨Sum.inl p, rfl⟩⟩ : K'))
        | inr pb =>
          dsimp only [z, Sum.elim_inr]
          exact mul_mem
            (algebraicClosure_mono hL'_le_K'
              (mem_algebraicClosure_of_le hL_le_L' (hWk1_alg pb.2.1 (hB'W pb.2.2))))
            (mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap
              (⟨_, IntermediateField.subset_adjoin ℚ _ ⟨Sum.inl pb.1, rfl⟩⟩ : K')))
      · dsimp only
        cases s with
        | inl p =>
          have hexp : Complex.exp (z (Sum.inl p)) = (p.1 : ℂ) := by
            simp only [z, Sum.elim_inl]
            rw [← Complex.ofReal_exp, Real.exp_log (Nat.cast_pos.mpr (hS_prime p.1 p.2).pos)]
            simp
          rw [hexp]
          exact mem_algebraicClosure_iff.mpr
            (isAlgebraic_algebraMap (⟨_, by exact_mod_cast K'.algebraMap_mem (p.1 : ℚ)⟩ : K'))
        | inr pb =>
          have hexp : Complex.exp (z (Sum.inr pb)) = Y' pb := by
            simp only [z, Sum.elim_inr, Y']
            rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, mul_comm,
              ← Real.rpow_def_of_pos (Nat.cast_pos.mpr (hS_prime pb.1.1 pb.1.2).pos)]
          rw [hexp]
          exact mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap
            (⟨_, IntermediateField.subset_adjoin ℚ _ ⟨Sum.inr pb, rfl⟩⟩ : K'))
    exact ⟨B', hB'W, hliB', hspanB', algebraicIndependent_of_card_le_trdeg_adjoin
      ((schanuel_trdeg_fintype hS z hz_li).trans (trdeg_le_of_le_algebraicClosure hadj_le))⟩

end Papers.arxiv_2102_02777
