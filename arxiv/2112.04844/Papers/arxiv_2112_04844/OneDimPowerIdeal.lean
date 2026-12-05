module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lizhong Chu, Dancheng Lu, "The
   $a_0$-invariants of powers of a two-dimensional squarefree monomial ideal", arXiv:2112.04844,
   https://arxiv.org/abs/2112.04844, DOI: https://doi.org/10.1142/s0219498824500518. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.StanleyReisner.EdgeIdealPowers

/-!
# One-Dimensional Stanley–Reisner Power Ideals and Isomorphism Transport

Shared combinatorial and monomial-ideal infrastructure for powers of Stanley–Reisner ideals
`(Δ.oneDimComplex.stanleyReisnerIdeal R) ^ n` of one-dimensional complexes in Sections 2–3 of
Chu–Lu (`arXiv:2112.04844`), including minimal monomial generator classification, list-sum
factorization, and transport of `0`-th critical exponents along graph isomorphisms.

## Main declarations

* `Papers.«arxiv-2112.04844».isSquarefreeMonomialIdeal_oneDim`,
  `Papers.«arxiv-2112.04844».isMonomialIdeal_oneDim`,
  `Papers.«arxiv-2112.04844».oneDim_stanleyReisnerIdeal_le_idealOfVars`: basic ideal properties of
  `Δ.oneDimComplex.stanleyReisnerIdeal R`.
* `Papers.«arxiv-2112.04844».monomial_mem_oneDim_iff`,
  `Papers.«arxiv-2112.04844».monomial_single_add_single_mem_oneDim`,
  `Papers.«arxiv-2112.04844».monomial_triple_mem_oneDim`,
  `Papers.«arxiv-2112.04844».mem_minimalMonomialExponents_oneDim_iff`: membership and minimal
  monomial generators of `Δ.oneDimComplex.stanleyReisnerIdeal R`.
* `Papers.«arxiv-2112.04844».monomial_list_sum_mem_pow`,
  `Papers.«arxiv-2112.04844».monomial_mem_pow_iff_exists_list_minimal`: list-factorization
  characterization of `(I ^ n)` for monomial ideals.
* `Papers.«arxiv-2112.04844».isZeroCriticalExponent_oneDimComplex_pow_of_iso`: graph-isomorphism
  transport of `0`-th critical exponents of `(Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n`.

## Source correspondence

`main.tex` (`arXiv:2112.04844`):
* Section 1.2 & Section 3 (Preliminaries for `oneDimComplex` ideals, minimal generators, and
  graph-isomorphism invariance of critical exponents).
-/

@[expose] public section

namespace Papers.arxiv_2112_04844

open MvPolynomial SimpleGraph

section OneDimPowerIdeal

/-- Any member of a list of exponent vectors is bounded above by the list sum, and has total
degree at most the total degree of the list sum. -/
lemma mem_list_le_sum {V : Type*} : ∀ {l : List (V →₀ ℕ)} {m : V →₀ ℕ}, m ∈ l → m ≤ l.sum
  | [], _, hm => by simp at hm
  | _ :: _, _, hm => (List.mem_cons.mp hm).elim (fun h ↦ h ▸ le_add_right le_rfl)
      (fun h ↦ (mem_list_le_sum h).trans (le_add_left le_rfl))

private lemma deg_add {V : Type*} (a b : V →₀ ℕ) :
    (a + b).sum (fun _ c ↦ c) = a.sum (fun _ c ↦ c) + b.sum (fun _ c ↦ c) :=
  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- Lower bound for an additive weight function on a list sum from a per-element lower bound. -/
lemma list_weighted_sum_ge {V : Type*} (w : (V →₀ ℕ) → ℕ)
    (hadd : ∀ a b, w (a + b) = w a + w b) (c : ℕ) :
    ∀ l : List (V →₀ ℕ), (∀ m ∈ l, c ≤ w m) → c * l.length ≤ w l.sum
  | [], _ => by simp
  | x :: xs, hl => by
    rw [List.length_cons, Nat.mul_succ, List.sum_cons, hadd]
    have := hl x List.mem_cons_self
    have := list_weighted_sum_ge w hadd c xs fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)
    omega

/-- Coordinate evaluation of a replicated exponent list sum. -/
lemma list_sum_replicate_apply {V : Type*} (k : ℕ) (g : V →₀ ℕ) (z : V) :
    (List.replicate k g).sum z = k * g z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.sum_cons, Finsupp.add_apply, ih, add_mul, one_mul, add_comm]

/-- Sum of `k` copies of `single u 1 + single v 1 + single w 1`. -/
lemma list_replicate_sum_triple {V : Type*} (k : ℕ) (u v w : V) :
    (List.replicate k (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1)).sum =
      Finsupp.single u k + Finsupp.single v k + Finsupp.single w k := by
  classical
  ext z
  simp only [list_sum_replicate_apply, Finsupp.add_apply, Finsupp.single_apply, mul_add]
  split_ifs <;> simp

/-- Coordinatewise lower bound for `single u 1 + single v 1 ≤ m` when `u ≠ v`. -/
lemma pair_le_of_one_le {V : Type*} {m : V →₀ ℕ} {u v : V} (huv : u ≠ v)
    (hu : 1 ≤ m u) (hv : 1 ≤ m v) : Finsupp.single u 1 + Finsupp.single v 1 ≤ m := fun z ↦ by
  simp only [Finsupp.add_apply]
  by_cases hzu : z = u
  · subst hzu; rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne huv, add_zero]; exact hu
  · by_cases hzv : z = v
    · subst hzv; rw [Finsupp.single_eq_of_ne huv.symm, Finsupp.single_eq_same, zero_add]; exact hv
    · simp [Finsupp.single_eq_of_ne hzu, Finsupp.single_eq_of_ne hzv]

/-- Coordinatewise lower bound for `single u 1 + single v 1 + single w 1 ≤ m`
for distinct `u`, `v`, `w`. -/
lemma triple_le_of_one_le {V : Type*} {m : V →₀ ℕ} {u v w : V} (huv : u ≠ v)
    (huw : u ≠ w) (hvw : v ≠ w) (hu : 1 ≤ m u) (hv : 1 ≤ m v) (hw : 1 ≤ m w) :
    Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1 ≤ m := fun z ↦ by
  simp only [Finsupp.add_apply]
  by_cases hzu : z = u
  · subst hzu
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne huv, Finsupp.single_eq_of_ne huw]; omega
  · by_cases hzv : z = v
    · subst hzv
      rw [Finsupp.single_eq_of_ne huv.symm, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hvw]
      omega
    · by_cases hzw : z = w
      · subst hzw
        rw [Finsupp.single_eq_of_ne huw.symm, Finsupp.single_eq_of_ne hvw.symm,
          Finsupp.single_eq_same]; omega
      · simp [Finsupp.single_eq_of_ne hzu, Finsupp.single_eq_of_ne hzv,
          Finsupp.single_eq_of_ne hzw]

/-- `Δ.oneDimComplex.stanleyReisnerIdeal R` is a squarefree monomial ideal. -/
lemma isSquarefreeMonomialIdeal_oneDim {V R : Type*} [CommSemiring R]
    (Δ : SimpleGraph V) : IsSquarefreeMonomialIdeal (Δ.oneDimComplex.stanleyReisnerIdeal R) := by
  rw [AbstractSimplicialComplex.stanleyReisnerIdeal_def]
  exact isSquarefreeMonomialIdeal_stanleyReisnerIdeal R _

/-- `Δ.oneDimComplex.stanleyReisnerIdeal R` is a monomial ideal. -/
lemma isMonomialIdeal_oneDim {V R : Type*} [CommSemiring R] (Δ : SimpleGraph V) :
    IsMonomialIdeal (Δ.oneDimComplex.stanleyReisnerIdeal R) :=
  (isSquarefreeMonomialIdeal_oneDim Δ).isMonomialIdeal

/-- `Δ.oneDimComplex.stanleyReisnerIdeal R` is contained in `idealOfVars V R`. -/
lemma oneDim_stanleyReisnerIdeal_le_idealOfVars {V R : Type*} [CommSemiring R]
    (Δ : SimpleGraph V) : Δ.oneDimComplex.stanleyReisnerIdeal R ≤ idealOfVars V R := by
  rw [AbstractSimplicialComplex.stanleyReisnerIdeal_def, faceIdeal_oneDimComplex,
    ← coordVarIdeal_univ]
  intro f hf
  rw [mem_coordVarIdeal_iff]; intro m hm
  have hnot := (mem_stanleyReisnerIdeal_iff R).mp hf m hm
  have hne : m.support.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hnot ⟨by simp [hemp], by simp [hemp]⟩
  obtain ⟨v, hv⟩ := hne
  exact ⟨v, Set.mem_univ v, Finsupp.mem_support_iff.mp hv⟩

/-- Monomial membership criterion for `Δ.oneDimComplex.stanleyReisnerIdeal R`. -/
lemma monomial_mem_oneDim_iff {V R : Type*} [CommSemiring R] [Nontrivial R]
    {Δ : SimpleGraph V} {a : V →₀ ℕ} :
    monomial a (1 : R) ∈ Δ.oneDimComplex.stanleyReisnerIdeal R ↔
      ¬ (Δ.IsClique (a.support : Set V) ∧ a.support.card ≤ 2) := by
  classical
  rw [AbstractSimplicialComplex.stanleyReisnerIdeal_def, faceIdeal_oneDimComplex,
    mem_stanleyReisnerIdeal_iff]
  have hsupp : (monomial a (1 : R)).support = {a} := by
    rw [support_monomial, ite_eq_right_iff.mpr fun h ↦ (one_ne_zero h).elim]
  simp only [hsupp, Finset.mem_singleton, forall_eq, mem_oneDimLowerSet_iff,
    Set.encard_coe_eq_coe_finsetCard]
  exact not_congr (and_congr_right fun _ ↦ by exact_mod_cast Iff.rfl)

/-- Every non-edge `{u, v}` yields a quadratic monomial in
`Δ.oneDimComplex.stanleyReisnerIdeal R`. -/
lemma monomial_single_add_single_mem_oneDim {V R : Type*} [CommSemiring R]
    {Δ : SimpleGraph V} {u v : V} (hne : u ≠ v) (hnadj : ¬ Δ.Adj u v) :
    monomial (Finsupp.single u 1 + Finsupp.single v 1) (1 : R) ∈
      Δ.oneDimComplex.stanleyReisnerIdeal R := by
  rw [show monomial (Finsupp.single u 1 + Finsupp.single v 1) (1 : R) = X u * X v by
    rw [X, X, monomial_mul_monomial, mul_one]]
  exact mul_X_mem_stanleyReisnerIdeal_oneDimComplex_of_not_adj hne hnadj

/-- Every triple of distinct vertices yields a cubic monomial in
`Δ.oneDimComplex.stanleyReisnerIdeal R`. -/
lemma monomial_triple_mem_oneDim {V R : Type*} [CommSemiring R]
    (Δ : SimpleGraph V) {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    monomial (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1) (1 : R) ∈
      Δ.oneDimComplex.stanleyReisnerIdeal R := by
  rw [show monomial (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1) (1 : R) =
      X u * X v * X w by
    rw [X, X, X, monomial_mul_monomial, monomial_mul_monomial, mul_one, mul_one]]
  exact mul_X_mul_X_mem_stanleyReisnerIdeal_oneDimComplex Δ huv huw hvw

/-- A product of `l.length` monomials in `I` belongs to `I ^ l.length`. -/
lemma monomial_list_sum_mem_pow {V R : Type*} [CommSemiring R]
    {I : Ideal (MvPolynomial V R)} :
    ∀ (l : List (V →₀ ℕ)), (∀ m ∈ l, monomial m (1 : R) ∈ I) →
      monomial l.sum (1 : R) ∈ I ^ l.length
  | [], _ => by simp [Ideal.one_eq_top]
  | x :: xs, hl => by
    rw [List.length_cons, pow_succ, List.sum_cons, add_comm,
      show monomial (xs.sum + x) (1 : R) = monomial xs.sum 1 * monomial x 1 by
        rw [monomial_mul_monomial, mul_one]]
    exact Ideal.mul_mem_mul
      (monomial_list_sum_mem_pow xs fun y hy ↦ hl y (List.mem_cons_of_mem _ hy))
      (hl x List.mem_cons_self)

/-- Monomial membership in `I ^ n` is equivalent to dominating a sum of `n` minimal generators. -/
lemma monomial_mem_pow_iff_exists_list_minimal {V R : Type*} [CommSemiring R]
    [Nontrivial R] {I : Ideal (MvPolynomial V R)} (hI : IsMonomialIdeal I) {n : ℕ}
    {a : V →₀ ℕ} :
    monomial a (1 : R) ∈ I ^ n ↔
      ∃ l : List (V →₀ ℕ), l.length = n ∧ (∀ m ∈ l, m ∈ minimalMonomialExponents I) ∧
        l.sum ≤ a := by
  refine ⟨?_, fun ⟨l, hlen, hmin, hle⟩ ↦ monomial_one_mem_of_le hle
    (hlen ▸ monomial_list_sum_mem_pow l fun m hm ↦ (hmin m hm).prop)⟩
  induction n generalizing a with
  | zero => intro _; exact ⟨[], rfl, by simp, bot_le⟩
  | succ n ih =>
    intro ha; rw [pow_succ] at ha
    obtain ⟨α, hα, β, hβ, hle⟩ := ((hI.pow n).mem_monomialUpperSet_mul_iff hI).mp ha
    obtain ⟨l, hlen, hlmin, hlsum⟩ := ih hα
    obtain ⟨m, hm, hmβ⟩ := exists_minimalMonomialExponents_le hβ
    refine ⟨m :: l, by simp [hlen], fun x hx ↦
      (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hm) (hlmin x), ?_⟩
    rw [List.sum_cons, add_comm]; exact (add_le_add hlsum hmβ).trans hle

/-- Classification of minimal monomial exponents of `Δ.oneDimComplex.stanleyReisnerIdeal R` into
non-edges `{u, v}` and triangles `{u, v, w}`. -/
lemma mem_minimalMonomialExponents_oneDim_iff {V R : Type*} [CommSemiring R]
    [Nontrivial R] {Δ : SimpleGraph V} {m : V →₀ ℕ} :
    m ∈ minimalMonomialExponents (Δ.oneDimComplex.stanleyReisnerIdeal R) ↔
      (∃ u v, u ≠ v ∧ ¬ Δ.Adj u v ∧ m = Finsupp.single u 1 + Finsupp.single v 1) ∨
      (∃ u v w, Δ.Adj u v ∧ Δ.Adj v w ∧ Δ.Adj u w ∧
        m = Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1) := by
  classical
  constructor
  · intro hm
    have hmem : ¬ (Δ.IsClique (m.support : Set V) ∧ m.support.card ≤ 2) :=
      monomial_mem_oneDim_iff.mp hm.prop
    have h1 : ∀ x ∈ m.support, 1 ≤ m x := fun x hx ↦
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hx)
    by_cases hcl : Δ.IsClique (m.support : Set V)
    · have hcard : 3 ≤ m.support.card := by
        by_contra hlt; exact hmem ⟨hcl, by omega⟩
      obtain ⟨s, hs, hscard⟩ := Finset.exists_subset_card_eq hcard
      obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hscard
      have hu : u ∈ m.support := hs (by simp)
      have hv : v ∈ m.support := hs (by simp)
      have hw : w ∈ m.support := hs (by simp)
      have ht_eq := hm.eq_of_le (monomial_triple_mem_oneDim Δ huv huw hvw)
        (triple_le_of_one_le huv huw hvw (h1 _ hu) (h1 _ hv) (h1 _ hw))
      exact Or.inr ⟨u, v, w, hcl hu hv huv, hcl hv hw hvw, hcl hu hw huw, ht_eq.symm⟩
    · rw [isClique_iff, Set.Pairwise] at hcl; push Not at hcl
      obtain ⟨u, hu, v, hv, huv, hnadj⟩ := hcl
      have hp_eq := hm.eq_of_le (monomial_single_add_single_mem_oneDim huv hnadj)
        (pair_le_of_one_le huv (h1 _ hu) (h1 _ hv))
      exact Or.inl ⟨u, v, huv, hnadj, hp_eq.symm⟩
  · rintro (⟨u, v, huv, hnadj, rfl⟩ | ⟨u, v, w, huv, hvw, huw, rfl⟩)
    · refine ⟨monomial_single_add_single_mem_oneDim huv hnadj, fun c hc hcle ↦ ?_⟩
      have hsub : c.support ⊆ {u, v} := fun z hz ↦ by
        have hpos : 0 < (Finsupp.single u 1 + Finsupp.single v 1 : V →₀ ℕ) z :=
          lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hz)) (hcle z)
        by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        simp [Finsupp.single_eq_of_ne hnot.1, Finsupp.single_eq_of_ne hnot.2] at hpos
      have hcard_le : c.support.card ≤ 2 :=
        (Finset.card_le_card hsub).trans (by rw [Finset.card_pair huv])
      have hnot_cl : ¬ Δ.IsClique (c.support : Set V) := fun hcl ↦
        monomial_mem_oneDim_iff.mp hc ⟨hcl, hcard_le⟩
      have hu : u ∈ c.support := by_contra fun hnu ↦ hnot_cl fun x hx y hy hxy ↦ by
        have hxv : x = v := Finset.mem_singleton.mp
          ((Finset.mem_insert.mp (hsub hx)).resolve_left fun h ↦ hnu (h ▸ hx))
        have hyv : y = v := Finset.mem_singleton.mp
          ((Finset.mem_insert.mp (hsub hy)).resolve_left fun h ↦ hnu (h ▸ hy))
        exact (hxy (hxv.trans hyv.symm)).elim
      have hv : v ∈ c.support := by_contra fun hnv ↦ hnot_cl fun x hx y hy hxy ↦ by
        have hxu : x = u := (Finset.mem_insert.mp (hsub hx)).resolve_right
          fun h ↦ hnv (Finset.mem_singleton.mp h ▸ hx)
        have hyu : y = u := (Finset.mem_insert.mp (hsub hy)).resolve_right
          fun h ↦ hnv (Finset.mem_singleton.mp h ▸ hy)
        exact (hxy (hxu.trans hyu.symm)).elim
      exact pair_le_of_one_le huv
        (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hu))
        (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv))
    · refine ⟨monomial_triple_mem_oneDim Δ huv.ne huw.ne hvw.ne, fun c hc hcle ↦ ?_⟩
      have hsub : c.support ⊆ {u, v, w} := fun z hz ↦ by
        have hpos : 0 < (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1 :
            V →₀ ℕ) z :=
          lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hz)) (hcle z)
        by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        simp [Finsupp.single_eq_of_ne hnot.1, Finsupp.single_eq_of_ne hnot.2.1,
          Finsupp.single_eq_of_ne hnot.2.2] at hpos
      have hcl : Δ.IsClique (c.support : Set V) :=
        (is3Clique_triple_iff.mpr ⟨huv, huw, hvw⟩).1.subset (Finset.coe_subset.mpr hsub)
      have hcard_gt : 2 < c.support.card := by
        by_contra hle; exact monomial_mem_oneDim_iff.mp hc ⟨hcl, le_of_not_gt hle⟩
      have h3 : ({u, v, w} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [huv.ne, huw.ne]), Finset.card_pair hvw.ne]
      have hsupp_eq : c.support = {u, v, w} := Finset.eq_of_subset_of_card_le hsub (by omega)
      have hmem1 : ∀ x ∈ ({u, v, w} : Finset V), 1 ≤ c x := fun x hx ↦
        Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (hsupp_eq ▸ hx))
      exact triple_le_of_one_le huv.ne huw.ne hvw.ne
        (hmem1 u (by simp)) (hmem1 v (by simp)) (hmem1 w (by simp))

private lemma mapDomain_mem_minimal_oneDim {V₁ V₂ R : Type*} [CommSemiring R] [Nontrivial R]
    {Δ₁ : SimpleGraph V₁} {Δ₂ : SimpleGraph V₂} (e : Δ₁ ≃g Δ₂) {m : V₁ →₀ ℕ}
    (hm : m ∈ minimalMonomialExponents (Δ₁.oneDimComplex.stanleyReisnerIdeal R)) :
    m.mapDomain e ∈ minimalMonomialExponents (Δ₂.oneDimComplex.stanleyReisnerIdeal R) := by
  rw [mem_minimalMonomialExponents_oneDim_iff] at hm ⊢
  rcases hm with ⟨u, v, huv, hnadj, rfl⟩ | ⟨u, v, w, huv, hvw, huw, rfl⟩
  · refine Or.inl ⟨e u, e v, e.injective.ne huv, by rwa [e.map_rel_iff], ?_⟩
    simp [Finsupp.mapDomain_add]
  · refine Or.inr ⟨e u, e v, e w, e.map_rel_iff.mpr huv, e.map_rel_iff.mpr hvw,
      e.map_rel_iff.mpr huw, ?_⟩
    simp [Finsupp.mapDomain_add]

private lemma mapDomain_le_of_le {V₁ V₂ : Type*} {f : V₁ → V₂} (hf : Function.Injective f)
    {a b : V₁ →₀ ℕ} (h : a ≤ b) : a.mapDomain f ≤ b.mapDomain f := fun y ↦ by
  by_cases hy : y ∈ Set.range f
  · obtain ⟨x, rfl⟩ := hy
    rw [Finsupp.mapDomain_apply_of_injective hf, Finsupp.mapDomain_apply_of_injective hf]
    exact h x
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hy, Finsupp.mapDomain_of_notMem_range _ _ hy]

private lemma mapDomain_list_sum {V₁ V₂ : Type*} (f : V₁ → V₂) (l : List (V₁ →₀ ℕ)) :
    (l.map (Finsupp.mapDomain f)).sum = l.sum.mapDomain f := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [Finsupp.mapDomain_add, ih]

private lemma monomial_mapDomain_mem_oneDim_pow_of_iso {V₁ V₂ R : Type*} [CommSemiring R]
    [Nontrivial R] {Δ₁ : SimpleGraph V₁} {Δ₂ : SimpleGraph V₂} (e : Δ₁ ≃g Δ₂) {n : ℕ}
    {a : V₁ →₀ ℕ}
    (ha : monomial a (1 : R) ∈ (Δ₁.oneDimComplex.stanleyReisnerIdeal R) ^ n) :
    monomial (a.mapDomain e) (1 : R) ∈ (Δ₂.oneDimComplex.stanleyReisnerIdeal R) ^ n := by
  rw [monomial_mem_pow_iff_exists_list_minimal (isMonomialIdeal_oneDim Δ₁)] at ha
  rw [monomial_mem_pow_iff_exists_list_minimal (isMonomialIdeal_oneDim Δ₂)]
  obtain ⟨l, hlen, hmin, hle⟩ := ha
  refine ⟨l.map (Finsupp.mapDomain e), by simp [hlen], fun m hm ↦ ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    exact mapDomain_mem_minimal_oneDim e (hmin x hx)
  · rw [mapDomain_list_sum]
    exact mapDomain_le_of_le e.injective hle

private lemma mapDomain_symm_mapDomain {V₁ V₂ : Type*} {Δ₁ : SimpleGraph V₁} {Δ₂ : SimpleGraph V₂}
    (e : Δ₁ ≃g Δ₂) (a : V₁ →₀ ℕ) : (a.mapDomain e).mapDomain e.symm = a := by
  ext x
  have h1 : ((a.mapDomain e).mapDomain e.symm) (e.symm (e x)) = (a.mapDomain e) (e x) :=
    Finsupp.mapDomain_apply_of_injective e.symm.injective _ _
  rw [e.symm_apply_apply, Finsupp.mapDomain_apply_of_injective e.injective] at h1
  exact h1

/-- Transport of `0`-th critical exponents of `(Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n`
along a graph isomorphism `e : Δ₁ ≃g Δ₂`. -/
theorem isZeroCriticalExponent_oneDimComplex_pow_of_iso {V₁ V₂ K : Type*} [CommRing K]
    [IsReduced K] [Nontrivial K] {Δ₁ : SimpleGraph V₁} {Δ₂ : SimpleGraph V₂} (e : Δ₁ ≃g Δ₂)
    {n : ℕ} {a : V₁ →₀ ℕ}
    (ha : IsZeroCriticalExponent ((Δ₁.oneDimComplex.stanleyReisnerIdeal K) ^ n) a) :
    IsZeroCriticalExponent ((Δ₂.oneDimComplex.stanleyReisnerIdeal K) ^ n) (a.mapDomain e) := by
  rw [isZeroCriticalExponent_iff ((isMonomialIdeal_oneDim Δ₂).pow n)]
  obtain ⟨hna, hall⟩ := (isZeroCriticalExponent_iff ((isMonomialIdeal_oneDim Δ₁).pow n)).mp ha
  refine ⟨fun hmem ↦ hna ?_, fun v ↦ ?_⟩
  · have hback := monomial_mapDomain_mem_oneDim_pow_of_iso e.symm hmem
    rwa [mapDomain_symm_mapDomain e] at hback
  · obtain ⟨k, hk⟩ := hall (e.symm v)
    refine ⟨k, ?_⟩
    have hdom : a.mapDomain e + Finsupp.single v k =
        (a + Finsupp.single (e.symm v) k).mapDomain e := by
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, e.apply_symm_apply]
    rw [hdom]
    exact monomial_mapDomain_mem_oneDim_pow_of_iso e hk

end OneDimPowerIdeal

end Papers.arxiv_2112_04844
