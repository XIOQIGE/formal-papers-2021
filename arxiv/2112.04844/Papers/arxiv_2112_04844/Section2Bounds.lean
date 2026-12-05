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
public import Papers.arxiv_2112_04844.ConcreteGraphs
public import Papers.arxiv_2112_04844.OddCycles
public import Papers.arxiv_2112_04844.StructuralGraphs

/-!
# Section 2 Critical-Exponent Bounds, `G₁`/`G₂` Extraction, and Non-Adjacent Odd Cycles

Formalizes the core critical-exponent bounds and cycle-adjacency theorems of Section 2 of
Chu–Lu (`arXiv:2112.04844`, `main.tex` lines 390–627) under
standard Lean axioms: isomorphism invariance, low-power vanishing, Proposition 2.3
(`\label{three}`), Lemma 2.5 (`\label{G1G2}`), Proposition 2.8 (`\label{cycle}`), Corollary 2.9,
and Proposition 2.10 (`\label{2n}`).

## Main declarations

* `Papers.«arxiv-2112.04844».isZeroCriticalExponent_edgeIdeal_pow_of_iso`,
  `Papers.«arxiv-2112.04844».not_isZeroCriticalExponent_edgeIdeal_pow_of_le_one`,
  `Papers.«arxiv-2112.04844».three_le_sum_of_isZeroCriticalExponent_edgeIdeal_sq`: isomorphism
  invariance, vanishing for `n ≤ 1`, and lower bound `3 ≤ |a|` at `n = 2`.
* `Papers.«arxiv-2112.04844».sum_le_two_mul_of_isZeroCriticalExponent_edgeIdeal_pow`,
  `Papers.«arxiv-2112.04844».extremal_sum_eq_two_mul_sub_one_or_two_mul`: Proposition 2.3.
* `Papers.«arxiv-2112.04844».exists_isZeroCriticalExponent_of_embedding_G1_or_G2`: Lemma 2.5.
* `Papers.«arxiv-2112.04844».sum_rem_le_one_of_forall_areAdjacentCycles`,
  `Papers.«arxiv-2112.04844».sum_le_two_mul_sub_one_of_forall_areAdjacentCycles`,
  `Papers.«arxiv-2112.04844».graphG3_odd_cycles_le_three_areAdjacentCycles`: sharp repaired
  Proposition 2.8 and Corollary 2.9 (`≤ 2 * n`) and the `graphG3` erratum witness for `≤ n`.
* `Papers.«arxiv-2112.04844».exists_isZeroCriticalExponent_two_mul_of_hasNonAdjacentOddCycles`,
  `Papers.«arxiv-2112.04844».exists_isZeroCriticalExponent_graphG3_cube`: Proposition 2.10 and
  the `graphG3` cube witness.

## Formalization notes

* Proposition 2.8 (`\label{cycle}`) and Corollary 2.9 in `arXiv:2112.04844` state
  `ℓ(C₁) + ℓ(C₂) ≤ n`, which fails for `G = \mathbb{G}_3` and `n = 3` (all odd cycles have
  length `≥ 3`, so `ℓ(C₁) + ℓ(C₂) ≥ 6 > 3`, yet `I(\mathbb{G}_3)^3` has a `0`-th critical
  exponent of degree `6 = 2n`). The sharp repaired hypothesis is `ℓ(C₁) + ℓ(C₂) ≤ 2n`.
-/

public section

namespace Papers.arxiv_2112_04844

open MvPolynomial SimpleGraph

section HelpersAndIso

private lemma deg_add {V : Type*} (a b : V →₀ ℕ) :
    (a + b).sum (fun _ c ↦ c) = a.sum (fun _ c ↦ c) + b.sum (fun _ c ↦ c) :=
  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

private lemma deg_mono {V : Type*} {a b : V →₀ ℕ} (h : a ≤ b) :
    a.sum (fun _ c ↦ c) ≤ b.sum (fun _ c ↦ c) :=
  let ⟨_, hd⟩ := exists_add_of_le h; hd ▸ (deg_add _ _ ▸ Nat.le_add_right _ _)

private lemma deg_mapDomain {V₁ V₂ : Type*} (f : V₁ → V₂) (a : V₁ →₀ ℕ) :
    (a.mapDomain f).sum (fun _ c ↦ c) = a.sum (fun _ c ↦ c) :=
  Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- Scalar multiple of the exponent vector of an unordered edge `s(u, v)`. -/
lemma smul_edgeSym2Exponent {V : Type*} (k : ℕ) (u v : V) :
    k • edgeSym2Exponent s(u, v) = Finsupp.single u k + Finsupp.single v k := by
  rw [edgeSym2Exponent_mk, smul_add, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul,
    mul_one]

private lemma edgeMultisetExponent_replicate {V : Type*} (k : ℕ) (e : Sym2 V) :
    edgeMultisetExponent (Multiset.replicate k e) = k • edgeSym2Exponent e := by
  induction k with
  | zero => simp
  | succ _ ih => rw [Multiset.replicate_succ, edgeMultisetExponent_cons, ih, succ_nsmul']

private lemma edgeSym2Exponent_le_of_mem_edgeMultisetExponent {V : Type*} {e : Sym2 V}
    {es : Multiset (Sym2 V)} (he : e ∈ es) : edgeSym2Exponent e ≤ edgeMultisetExponent es := by
  classical
  rw [← Multiset.cons_erase he, edgeMultisetExponent_cons]
  exact le_self_add

/-- Membership of a monomial in `(G.edgeIdeal K) ^ n` via `k` copies of `s(u₀, v₀)` plus
`s(u₁, v₁)` and `s(u₂, v₂)`. -/
lemma monomial_mem_edgeIdeal_pow_of_two_add_rep {V K : Type*} [CommSemiring K]
    [Nontrivial K] {G : SimpleGraph V} {n k : ℕ} {a : V →₀ ℕ} {u₀ v₀ u₁ v₁ u₂ v₂ : V}
    (h₀ : G.Adj u₀ v₀) (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) (hk : k + 2 = n)
    (hle : edgeSym2Exponent s(u₁, v₁) + edgeSym2Exponent s(u₂, v₂) +
      k • edgeSym2Exponent s(u₀, v₀) ≤ a) :
    monomial a (1 : K) ∈ (G.edgeIdeal K) ^ n := by
  refine (monomial_mem_edgeIdeal_pow_iff (R := K)).mpr
    ⟨s(u₁, v₁) ::ₘ s(u₂, v₂) ::ₘ Multiset.replicate k s(u₀, v₀), by simp [hk],
      fun e he ↦ ?_, ?_⟩
  · simp only [Multiset.mem_cons, Multiset.mem_replicate] at he
    rcases he with rfl | rfl | ⟨_, rfl⟩
    · exact h₁
    · exact h₂
    · exact h₀
  · rw [edgeMultisetExponent_cons, edgeMultisetExponent_cons, edgeMultisetExponent_replicate,
      ← add_assoc]
    exact hle

/-- Membership of a monomial in `(G.edgeIdeal K) ^ n` via `k` copies of `s(u₀, v₀)` plus
`s(u₁, v₁)`, `s(u₂, v₂)`, and `s(u₃, v₃)`. -/
lemma monomial_mem_edgeIdeal_pow_of_three_add_rep {V K : Type*} [CommSemiring K]
    [Nontrivial K] {G : SimpleGraph V} {n k : ℕ} {a : V →₀ ℕ} {u₀ v₀ u₁ v₁ u₂ v₂ u₃ v₃ : V}
    (h₀ : G.Adj u₀ v₀) (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) (h₃ : G.Adj u₃ v₃) (hk : k + 3 = n)
    (hle : edgeSym2Exponent s(u₁, v₁) + edgeSym2Exponent s(u₂, v₂) +
      edgeSym2Exponent s(u₃, v₃) + k • edgeSym2Exponent s(u₀, v₀) ≤ a) :
    monomial a (1 : K) ∈ (G.edgeIdeal K) ^ n := by
  refine (monomial_mem_edgeIdeal_pow_iff (R := K)).mpr
    ⟨s(u₁, v₁) ::ₘ s(u₂, v₂) ::ₘ s(u₃, v₃) ::ₘ Multiset.replicate k s(u₀, v₀),
      by simp [hk], fun e he ↦ ?_, ?_⟩
  · simp only [Multiset.mem_cons, Multiset.mem_replicate] at he
    rcases he with rfl | rfl | rfl | ⟨_, rfl⟩
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₀
  · rw [edgeMultisetExponent_cons, edgeMultisetExponent_cons, edgeMultisetExponent_cons,
      edgeMultisetExponent_replicate, ← add_assoc, ← add_assoc]
    exact hle

private lemma adj_or_adj_of_indepNum_le_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hα : G.indepNum ≤ 2) {x y i : V} (hxy : x ≠ y) (hnxy : ¬ G.Adj x y)
    (hix : i ≠ x) (hiy : i ≠ y) : G.Adj i x ∨ G.Adj i y := by
  classical
  by_contra hnot; push Not at hnot
  have hind : G.IsIndepSet (({i, x, y} : Finset V) : Set V) := by
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first
      | exact (hab rfl).elim | exact hnot.1 | exact fun h ↦ hnot.1 h.symm
      | exact hnot.2 | exact fun h ↦ hnot.2 h.symm | exact hnxy | exact fun h ↦ hnxy h.symm
  have hcard3 : ({i, x, y} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hix, hiy]), Finset.card_pair hxy]
  have := hind.card_le_indepNum; omega

private lemma single_add_single_le_of_ne {V : Type*} {c : V →₀ ℕ} {u v : V}
    (hne : u ≠ v) (hu : 1 ≤ c u) (hv : 1 ≤ c v) :
    Finsupp.single u 1 + Finsupp.single v 1 ≤ c := fun z ↦ by
  rw [Finsupp.add_apply]
  by_cases hzu : z = u
  · rw [hzu, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, add_zero]; exact hu
  · by_cases hzv : z = v
    · rw [hzv, Finsupp.single_eq_of_ne hne.symm, Finsupp.single_eq_same, zero_add]; exact hv
    · simp [Finsupp.single_eq_of_ne hzu, Finsupp.single_eq_of_ne hzv]

private lemma single_add_single_le_of_add_single_le {V : Type*} {c : V →₀ ℕ} {x y v : V} {k : ℕ}
    (hne : x ≠ y) (hv : 1 ≤ c v)
    (hle : Finsupp.single x 1 + Finsupp.single y 1 ≤ c + Finsupp.single v k) :
    Finsupp.single x 1 + Finsupp.single y 1 ≤ c := fun z ↦ by
  by_cases hzv : z = v
  · rw [hzv]
    have h1 : (Finsupp.single x 1 + Finsupp.single y 1 : V →₀ ℕ) v ≤ 1 := by
      rw [Finsupp.add_apply]
      by_cases hvx : v = x
      · rw [hvx, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, add_zero]
      · by_cases hvy : v = y
        · rw [hvy, Finsupp.single_eq_of_ne (Ne.symm hne), Finsupp.single_eq_same, zero_add]
        · simp [Finsupp.single_eq_of_ne hvx, Finsupp.single_eq_of_ne hvy]
    exact h1.trans hv
  · have hz := hle z
    simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hzv, add_zero] at hz ⊢; exact hz

private lemma not_exists_edgeMultisetExponent_le_single {V : Type*} {G : SimpleGraph V}
    {es : Multiset (Sym2 V)} (hpos : 0 < es.card) (hes : ∀ e ∈ es, e ∈ G.edgeSet)
    {v₀ : V} {k : ℕ} (hle : edgeMultisetExponent es ≤ Finsupp.single v₀ k) : False := by
  obtain ⟨e, he⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
  refine Sym2.ind (fun x y hadj hle_e ↦ ?_) e (hes e he)
    ((edgeSym2Exponent_le_of_mem_edgeMultisetExponent he).trans hle)
  rw [edgeSym2Exponent_mk] at hle_e
  have hx : x = v₀ := by_contra fun h ↦ by
    have := hle_e x; simp [Finsupp.single_eq_of_ne h] at this
  have hy : y = v₀ := by_contra fun h ↦ by
    have := hle_e y; simp [Finsupp.single_eq_of_ne h] at this
  exact hadj.ne (hx.trans hy.symm)

private lemma mapDomain_le_of_le {V₁ V₂ : Type*} {f : V₁ → V₂} (hf : Function.Injective f)
    {a b : V₁ →₀ ℕ} (h : a ≤ b) : a.mapDomain f ≤ b.mapDomain f := fun y ↦ by
  by_cases hy : y ∈ Set.range f
  · obtain ⟨x, rfl⟩ := hy
    rw [Finsupp.mapDomain_apply_of_injective hf, Finsupp.mapDomain_apply_of_injective hf]
    exact h x
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hy, Finsupp.mapDomain_of_notMem_range _ _ hy]

private lemma mapDomain_symm_mapDomain {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (a : V₁ →₀ ℕ) : (a.mapDomain e).mapDomain e.symm = a := by
  ext x
  have h1 : ((a.mapDomain e).mapDomain e.symm) (e.symm (e x)) = (a.mapDomain e) (e x) :=
    Finsupp.mapDomain_apply_of_injective e.symm.injective _ _
  rwa [e.symm_apply_apply, Finsupp.mapDomain_apply_of_injective e.injective] at h1

private lemma edgeMultisetExponent_map_sym2 {V₁ V₂ : Type*} (f : V₁ → V₂)
    (es : Multiset (Sym2 V₁)) :
    edgeMultisetExponent (es.map (Sym2.map f)) = (edgeMultisetExponent es).mapDomain f := by
  induction es using Multiset.induction_on with
  | empty => simp
  | cons e es ih =>
    rw [Multiset.map_cons, edgeMultisetExponent_cons, edgeMultisetExponent_cons,
      Finsupp.mapDomain_add, ih]
    congr 1
    refine Sym2.ind (fun u v ↦ ?_) e
    simp [Sym2.map_mk, edgeSym2Exponent_mk, Finsupp.mapDomain_add, Finsupp.mapDomain_single]

private lemma monomial_mapDomain_mem_edgeIdeal_pow_of_iso {V₁ V₂ K : Type*} [CommSemiring K]
    [Nontrivial K] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) {n : ℕ}
    {a : V₁ →₀ ℕ} (ha : monomial a (1 : K) ∈ (G₁.edgeIdeal K) ^ n) :
    monomial (a.mapDomain e) (1 : K) ∈ (G₂.edgeIdeal K) ^ n := by
  obtain ⟨es, hcard, hes, hle⟩ := (monomial_mem_edgeIdeal_pow_iff (R := K)).mp ha
  refine (monomial_mem_edgeIdeal_pow_iff (R := K)).mpr
    ⟨es.map (Sym2.map e), by simpa using hcard, fun e' he' ↦ ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp he'
    refine Sym2.ind (fun u v hmem ↦ ?_) x (hes x hx)
    rwa [Sym2.map_mk, mem_edgeSet, e.map_rel_iff]
  · rw [edgeMultisetExponent_map_sym2]; exact mapDomain_le_of_le e.injective hle

private lemma isZeroCriticalExponent_edgeIdeal_pow_of_iso_dir {V₁ V₂ K : Type*} [CommRing K]
    [IsReduced K] [Nontrivial K] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂)
    {n : ℕ} {a : V₁ →₀ ℕ} (ha : IsZeroCriticalExponent ((G₁.edgeIdeal K) ^ n) a) :
    IsZeroCriticalExponent ((G₂.edgeIdeal K) ^ n) (a.mapDomain e) := by
  rw [isZeroCriticalExponent_iff ((G₂.edgeIdeal_isMonomialIdeal (R := K)).pow n)]
  obtain ⟨hna, hall⟩ :=
    (isZeroCriticalExponent_iff ((G₁.edgeIdeal_isMonomialIdeal (R := K)).pow n)).mp ha
  refine ⟨fun hmem ↦ hna ?_, fun v ↦ ?_⟩
  · have hback := monomial_mapDomain_mem_edgeIdeal_pow_of_iso e.symm hmem
    rwa [mapDomain_symm_mapDomain e] at hback
  · obtain ⟨k, hk⟩ := hall (e.symm v)
    refine ⟨k, ?_⟩
    have hdom : a.mapDomain e + Finsupp.single v k =
        (a + Finsupp.single (e.symm v) k).mapDomain e := by
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, e.apply_symm_apply]
    rw [hdom]
    exact monomial_mapDomain_mem_edgeIdeal_pow_of_iso e hk

/-- Graph-isomorphism invariance of `0`-th critical exponents for powers of edge ideals. -/
theorem isZeroCriticalExponent_edgeIdeal_pow_of_iso {V₁ V₂ K : Type*} [CommRing K] [IsReduced K]
    [Nontrivial K] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (n : ℕ)
    (a : V₁ →₀ ℕ) :
    IsZeroCriticalExponent ((G₁.edgeIdeal K) ^ n) a ↔
      IsZeroCriticalExponent ((G₂.edgeIdeal K) ^ n) (a.mapDomain e) :=
  ⟨isZeroCriticalExponent_edgeIdeal_pow_of_iso_dir e, fun h2 ↦ by
    have h1 := isZeroCriticalExponent_edgeIdeal_pow_of_iso_dir e.symm h2
    rwa [mapDomain_symm_mapDomain e] at h1⟩

private lemma hasDominatingTriangle_of_iso_dir {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (h : G₁.HasDominatingTriangle) :
    G₂.HasDominatingTriangle := by
  obtain ⟨a, b, c, hab, hbc, hac, hdom⟩ := h
  refine ⟨e a, e b, e c, e.map_rel_iff.mpr hab, e.map_rel_iff.mpr hbc,
    e.map_rel_iff.mpr hac, fun v ↦ ?_⟩
  rcases hdom (e.symm v) with h1 | h1 | h1
  · exact .inl (by simpa only [e.apply_symm_apply] using e.map_rel_iff.mpr h1)
  · exact .inr (.inl (by simpa only [e.apply_symm_apply] using e.map_rel_iff.mpr h1))
  · exact .inr (.inr (by simpa only [e.apply_symm_apply] using e.map_rel_iff.mpr h1))

/-- Graph-isomorphism invariance of `HasDominatingTriangle`. -/
lemma hasDominatingTriangle_of_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    G₁.HasDominatingTriangle ↔ G₂.HasDominatingTriangle :=
  ⟨hasDominatingTriangle_of_iso_dir e, hasDominatingTriangle_of_iso_dir e.symm⟩

/-- Graph-isomorphism invariance of `IsBipartite`. -/
lemma isBipartite_of_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) : G₁.IsBipartite ↔ G₂.IsBipartite :=
  ⟨fun ⟨c⟩ ↦ ⟨Coloring.mk (fun v ↦ c (e.symm v)) fun h ↦ c.valid (e.symm.map_rel_iff.mpr h)⟩,
    fun ⟨c⟩ ↦ ⟨Coloring.mk (fun v ↦ c (e v)) fun h ↦ c.valid (e.map_rel_iff.mpr h)⟩⟩

/-- For `n ≤ 1` and `[Nonempty V]`, `(G.edgeIdeal K) ^ n` has no `0`-th critical exponents. -/
theorem not_isZeroCriticalExponent_edgeIdeal_pow_of_le_one {V K : Type*} [Nonempty V] [CommRing K]
    [IsReduced K] [Nontrivial K] (G : SimpleGraph V) {n : ℕ} (hn : n ≤ 1) (a : V →₀ ℕ) :
    ¬ IsZeroCriticalExponent ((G.edgeIdeal K) ^ n) a := by
  intro ha
  have hlt := monomialOrder_lt_of_isZeroCriticalExponent
    (G.edgeIdeal_isMonomialIdeal (R := K)) (G.edgeIdeal_le_idealOfVars_self (R := K)) ha
  have hn1 : n = 1 := by omega
  subst hn1
  have ha0 : a = 0 := Finsupp.ext fun v ↦ by
    have hv := lt_of_isZeroCriticalExponent_pow_of_isSquarefreeMonomialIdeal
      (G.edgeIdeal_isSquarefreeMonomialIdeal (R := K)) ha v
    simp only [Finsupp.zero_apply]; omega
  subst ha0
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨k, hk⟩ := ((isZeroCriticalExponent_iff
    ((G.edgeIdeal_isMonomialIdeal (R := K)).pow 1)).mp ha).2 v₀
  rw [zero_add] at hk
  obtain ⟨es, hcard, hes, hle⟩ := (monomial_mem_edgeIdeal_pow_iff (R := K)).mp hk
  exact not_exists_edgeMultisetExponent_le_single (by omega) hes hle

/-- Every `0`-th critical exponent `a` of `(G.edgeIdeal K) ^ 2` has total degree at least `3`. -/
theorem three_le_sum_of_isZeroCriticalExponent_edgeIdeal_sq {V K : Type*} [Nonempty V]
    [CommRing K] [IsReduced K] [Nontrivial K] {G : SimpleGraph V} {a : V →₀ ℕ}
    (ha : IsZeroCriticalExponent ((G.edgeIdeal K) ^ 2) a) :
    3 ≤ a.sum (fun _ c ↦ c) := by
  obtain ⟨m, r, hgood⟩ := exists_isGoodDecomposition (G.edgeIdeal_le_idealOfVars_self (R := K)) a
  obtain ⟨hord, _, hrind⟩ :=
    isSquarefree_of_isGoodDecomposition_isZeroCriticalExponent ha hgood
  obtain ⟨rfl, hmmin⟩ := hgood
  obtain ⟨es, hcard, hes, rfl⟩ := (mem_minimalMonomialExponents_edgeIdeal_pow_iff (R := K)).mp hmmin
  obtain ⟨_, hall⟩ :=
    (isZeroCriticalExponent_iff ((G.edgeIdeal_isMonomialIdeal (R := K)).pow 2)).mp ha
  have hord_ne0 : monomialOrder (G.edgeIdeal K) (edgeMultisetExponent es + r) ≠ 0 := by
    intro h0
    have hes0 : es = 0 := Multiset.card_eq_zero.mp (hcard.trans h0)
    subst hes0; rw [edgeMultisetExponent_zero, zero_add] at hall
    by_cases hr0 : r = 0
    · subst hr0; obtain ⟨v₀⟩ := ‹Nonempty V›; obtain ⟨k, hk⟩ := hall v₀; rw [zero_add] at hk
      obtain ⟨es', hc', hes', hle'⟩ := (monomial_mem_edgeIdeal_pow_iff (R := K)).mp hk
      exact not_exists_edgeMultisetExponent_le_single (by omega) hes' hle'
    · obtain ⟨v₀, hv₀⟩ := Finsupp.support_nonempty_iff.mpr hr0; obtain ⟨k, hk⟩ := hall v₀
      obtain ⟨es', hc', hes', hle'⟩ := (monomial_mem_edgeIdeal_pow_iff (R := K)).mp hk
      obtain ⟨e, he⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < es'.card)
      refine Sym2.ind (fun x y hadj hle_e ↦ ?_) e (hes' e he)
        ((edgeSym2Exponent_le_of_mem_edgeMultisetExponent he).trans hle')
      rw [edgeSym2Exponent_mk] at hle_e
      have hxy := single_add_single_le_of_add_single_le hadj.ne
        (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv₀)) hle_e
      have hmem : ∀ t : V, 1 ≤ (Finsupp.single x 1 + Finsupp.single y 1 : V →₀ ℕ) t →
          t ∈ (r.support : Set V) := fun t ht ↦
        Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr (ne_of_gt (lt_of_lt_of_le ht (hxy t))))
      exact hrind (hmem x (by simp)) (hmem y (by simp)) hadj.ne hadj
  have hord1 : es.card = 1 := by omega
  obtain ⟨e, rfl⟩ := Multiset.card_eq_one.mp hord1
  have hr_ne0 : r ≠ 0 := by
    rintro rfl
    have heG : e ∈ G.edgeSet := hes e (Multiset.mem_singleton_self e)
    revert hall
    refine Sym2.ind (fun u v huv hall' ↦ ?_) e heG
    rw [mem_edgeSet] at huv
    obtain ⟨k, hk⟩ := hall' u
    rw [add_zero, edgeMultisetExponent_singleton, edgeSym2Exponent_mk] at hk
    obtain ⟨es', hc', hes', hle'⟩ := (monomial_mem_edgeIdeal_pow_iff (R := K)).mp hk
    have h24 : (edgeMultisetExponent es').sum (fun _ c ↦ c) = 4 := by
      rw [edgeMultisetExponent_sum_deg, hc']
    have he_le1 : ∀ e' ∈ es', e' ∈ G.edgeSet → edgeSym2Exponent e' u ≤ 1 := fun e' _ he' ↦ by
      refine Sym2.ind (fun x y hxy ↦ ?_) e' he'
      rw [mem_edgeSet] at hxy
      rw [edgeSym2Exponent_mk, Finsupp.add_apply]
      by_cases hx : x = u <;> by_cases hy : y = u
      · exact (hxy.ne (hx.trans hy.symm)).elim
      · rw [hx]; simp [Finsupp.single_eq_of_ne (Ne.symm hy)]
      · rw [hy]; simp [Finsupp.single_eq_of_ne (Ne.symm hx)]
      · simp [Finsupp.single_eq_of_ne (Ne.symm hx), Finsupp.single_eq_of_ne (Ne.symm hy)]
    have hes'_u : edgeMultisetExponent es' u ≤ es'.card := by
      clear hc' hle' h24
      induction es' using Multiset.induction_on with
      | empty => simp
      | cons e' ms ih =>
        rw [edgeMultisetExponent_cons, Finsupp.add_apply, Multiset.card_cons]
        have h1 := he_le1 e' (Multiset.mem_cons_self _ _) (hes' _ (Multiset.mem_cons_self _ _))
        have h2 := ih (fun x hx ↦ hes' x (Multiset.mem_cons_of_mem hx))
          (fun x hx ↦ he_le1 x (Multiset.mem_cons_of_mem hx))
        omega
    have hv_le : edgeMultisetExponent es' v ≤ 1 := by
      have h := hle' v
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne huv.ne.symm,
        zero_add, add_zero] at h; exact h
    have hother_zero : ∀ z : V, z ≠ u → z ≠ v → edgeMultisetExponent es' z = 0 := fun z hzu hzv ↦ by
      have h := hle' z
      simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hzu, Finsupp.single_eq_of_ne hzv,
        add_zero] at h; omega
    have hdeg_split : (edgeMultisetExponent es').sum (fun _ c ↦ c) =
        edgeMultisetExponent es' u + edgeMultisetExponent es' v := by
      classical
      have hsub : (edgeMultisetExponent es').support ⊆ {u, v} := fun z hz ↦ by
        by_contra hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact Finsupp.mem_support_iff.mp hz (hother_zero z hnot.1 hnot.2)
      rw [Finsupp.sum, Finset.sum_subset hsub (fun z _ hz ↦ Finsupp.notMem_support_iff.mp hz),
        Finset.sum_pair huv.ne]
    omega
  obtain ⟨w, hw⟩ := Finsupp.support_nonempty_iff.mpr hr_ne0
  have hr1 : 1 ≤ r.sum (fun _ c ↦ c) :=
    (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hw)).trans
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hw)
  rw [deg_add, edgeMultisetExponent_sum_deg, hord1]; omega

end HelpersAndIso

section Proposition23

/-- **Proposition 2.3 (degree upper bound)**: if `G.indepNum ≤ 2`, every `0`-th critical exponent
`a` of `(G.edgeIdeal K) ^ n` satisfies `|a| ≤ 2 * n`. -/
theorem sum_le_two_mul_of_isZeroCriticalExponent_edgeIdeal_pow {V K : Type*} [Finite V]
    [CommRing K] [IsReduced K] [Nontrivial K] {G : SimpleGraph V} (hα : G.indepNum ≤ 2)
    {n : ℕ} {a : V →₀ ℕ} (ha : IsZeroCriticalExponent ((G.edgeIdeal K) ^ n) a) :
    a.sum (fun _ c ↦ c) ≤ 2 * n := by
  obtain ⟨m, r, hgood⟩ := exists_isGoodDecomposition (G.edgeIdeal_le_idealOfVars_self (R := K)) a
  obtain ⟨hord, hrsqf, hrind⟩ :=
    isSquarefree_of_isGoodDecomposition_isZeroCriticalExponent ha hgood
  obtain ⟨rfl, hmmin⟩ := hgood
  obtain ⟨es, hcard, _, rfl⟩ := (mem_minimalMonomialExponents_edgeIdeal_pow_iff (R := K)).mp hmmin
  have hrdeg : r.sum (fun _ c ↦ c) ≤ 2 := by
    calc r.sum (fun _ c ↦ c) = ∑ v ∈ r.support, r v := rfl
      _ ≤ ∑ _v ∈ r.support, 1 := Finset.sum_le_sum fun v _ ↦ hrsqf v
      _ = r.support.card := by simp
      _ ≤ G.indepNum := hrind.card_le_indepNum
      _ ≤ 2 := hα
  rw [deg_add, edgeMultisetExponent_sum_deg, hcard]; omega

/-- **Proposition 2.3 (extremal degrees)**: if `[Finite V]`, `[Nonempty V]`, `G.indepNum ≤ 2`,
and `a` is an extremal `0`-th critical exponent of `(G.edgeIdeal K) ^ n`, then `|a| = 2 * n - 1` or
`|a| = 2 * n`. -/
theorem extremal_sum_eq_two_mul_sub_one_or_two_mul {V K : Type*} [Finite V] [Nonempty V]
    [CommRing K] [IsReduced K] [Nontrivial K] {G : SimpleGraph V} (hα : G.indepNum ≤ 2)
    {n : ℕ} {a : V →₀ ℕ} (ha : IsZeroCriticalExponent ((G.edgeIdeal K) ^ n) a)
    (hext : ∀ b : V →₀ ℕ, IsZeroCriticalExponent ((G.edgeIdeal K) ^ n) b →
      b.sum (fun _ c ↦ c) ≤ a.sum (fun _ c ↦ c)) :
    a.sum (fun _ c ↦ c) = 2 * n - 1 ∨ a.sum (fun _ c ↦ c) = 2 * n := by
  have hup := sum_le_two_mul_of_isZeroCriticalExponent_edgeIdeal_pow hα ha
  have hord := monomialOrder_lt_of_isZeroCriticalExponent
    (G.edgeIdeal_isMonomialIdeal (R := K)) (G.edgeIdeal_le_idealOfVars_self (R := K)) ha
  have hn_pos : 1 ≤ n := by omega
  by_contra hneither
  have hle2 : a.sum (fun _ c ↦ c) ≤ 2 * n - 2 := by omega
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let a' : V →₀ ℕ := a + Finsupp.single v₀ 1
  have ha'deg : a'.sum (fun _ c ↦ c) = a.sum (fun _ c ↦ c) + 1 := by
    simp [a', deg_add, Finsupp.sum_single_index]
  have hna' : monomial a' (1 : K) ∉ (G.edgeIdeal K) ^ n := fun hmem ↦ by
    obtain ⟨es, hcard, _, hle⟩ := (monomial_mem_edgeIdeal_pow_iff (R := K)).mp hmem
    have hdeg := deg_mono hle
    rw [edgeMultisetExponent_sum_deg, hcard, ha'deg] at hdeg; omega
  obtain ⟨_, hall⟩ :=
    (isZeroCriticalExponent_iff ((G.edgeIdeal_isMonomialIdeal (R := K)).pow n)).mp ha
  have ha' : IsZeroCriticalExponent ((G.edgeIdeal K) ^ n) a' :=
    (isZeroCriticalExponent_iff ((G.edgeIdeal_isMonomialIdeal (R := K)).pow n)).mpr
      ⟨hna', fun v ↦ let ⟨k, hk⟩ := hall v; ⟨k, monomial_one_mem_of_le
        (add_le_add (le_self_add : a ≤ a') le_rfl) hk⟩⟩
  have := hext a' ha'; omega

end Proposition23

section Lemma25

private lemma exists_isZeroCriticalExponent_of_paw_backbone {V K : Type*} [Finite V]
    [CommRing K] [IsReduced K] [Nontrivial K] {G : SimpleGraph V} (hα : G.indepNum ≤ 2)
    {n : ℕ} (hn : 3 ≤ n) {v₀ v₁ v₂ v₃ : V} (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂)
    (h02 : G.Adj v₀ v₂) (h23 : G.Adj v₂ v₃) (h13 : v₁ ≠ v₃)
    (hn13 : ¬ G.Adj v₁ v₃) :
    ∃ a : V →₀ ℕ,
      IsZeroCriticalExponent ((G.edgeIdeal K) ^ n) a ∧ a.sum (fun _ c ↦ c) = 2 * n - 1 := by
  let a : V →₀ ℕ := Finsupp.single v₀ (n - 2) + Finsupp.single v₁ (n - 2) +
    Finsupp.single v₂ 2 + Finsupp.single v₃ 1
  have hadeg : a.sum (fun _ c ↦ c) = 2 * n - 1 := by
    simp only [a, deg_add, Finsupp.sum_single_index]; omega
  refine ⟨a, (isZeroCriticalExponent_iff ((G.edgeIdeal_isMonomialIdeal (R := K)).pow n)).mpr
    ⟨fun hmem ↦ ?_, fun i ↦ ⟨1, ?_⟩⟩, hadeg⟩
  · obtain ⟨es, hcard, _, hle⟩ := (monomial_mem_edgeIdeal_pow_iff (R := K)).mp hmem
    have := deg_mono hle; rw [edgeMultisetExponent_sum_deg, hcard, hadeg] at this; omega
  · have hv2 : Finsupp.single v₂ 1 + Finsupp.single v₂ 1 = Finsupp.single v₂ 2 := by
      rw [← Finsupp.single_add]
    have hs_add (x : V) : Finsupp.single x 1 + Finsupp.single x (n - 3) =
        Finsupp.single x (n - 2) := by
      rw [← Finsupp.single_add]; congr 1; omega
    by_cases hi0 : i = v₀
    · rw [hi0]
      refine monomial_mem_edgeIdeal_pow_of_two_add_rep h01 h02 h23 (k := n - 2) (by omega) ?_
      rw [edgeSym2Exponent_mk, edgeSym2Exponent_mk, smul_edgeSym2Exponent]
      exact le_of_eq (by dsimp [a]; rw [← hv2]; ac_rfl)
    · by_cases hi1 : i = v₁
      · rw [hi1]
        refine monomial_mem_edgeIdeal_pow_of_two_add_rep h01 h12 h23 (k := n - 2) (by omega) ?_
        rw [edgeSym2Exponent_mk, edgeSym2Exponent_mk, smul_edgeSym2Exponent]
        exact le_of_eq (by dsimp [a]; rw [← hv2]; ac_rfl)
      · by_cases hi2 : i = v₂
        · rw [hi2]
          refine monomial_mem_edgeIdeal_pow_of_three_add_rep h01 h02 h12 h23 (k := n - 3)
            (by omega) ?_
          rw [edgeSym2Exponent_mk, edgeSym2Exponent_mk, edgeSym2Exponent_mk,
            smul_edgeSym2Exponent]
          exact le_of_eq (by
            dsimp [a]; rw [← hs_add v₀, ← hs_add v₁, ← hv2]; ac_rfl)
        · by_cases hi3 : i = v₃
          · rw [hi3]
            refine monomial_mem_edgeIdeal_pow_of_two_add_rep h01 h23 h23 (k := n - 2) (by omega) ?_
            rw [smul_edgeSym2Exponent, edgeSym2Exponent_mk]
            exact le_of_eq (by dsimp [a]; rw [← hv2]; ac_rfl)
          · rcases adj_or_adj_of_indepNum_le_two hα h13 hn13 hi1 hi3 with hiv1 | hiv3
            · refine monomial_mem_edgeIdeal_pow_of_three_add_rep h01 h02 hiv1.symm h23
                (k := n - 3) (by omega) ?_
              rw [edgeSym2Exponent_mk, edgeSym2Exponent_mk, edgeSym2Exponent_mk,
                smul_edgeSym2Exponent]
              exact le_of_eq (by
                dsimp [a]; rw [← hs_add v₀, ← hs_add v₁, ← hv2]; ac_rfl)
            · refine monomial_mem_edgeIdeal_pow_of_three_add_rep h01 h02 h12 hiv3.symm
                (k := n - 3) (by omega) ?_
              rw [edgeSym2Exponent_mk, edgeSym2Exponent_mk, edgeSym2Exponent_mk,
                smul_edgeSym2Exponent]
              exact le_of_eq (by
                dsimp [a]; rw [← hs_add v₀, ← hs_add v₁, ← hv2]; ac_rfl)

/-- **Lemma 2.5**: if `G.indepNum ≤ 2`, `3 ≤ n`, and `G` contains an induced subgraph isomorphic
to `\mathbb{G}_1` or `\mathbb{G}_2`, then `(G.edgeIdeal K) ^ n` admits a `0`-th critical
exponent of degree `2 * n - 1`. -/
theorem exists_isZeroCriticalExponent_of_embedding_G1_or_G2 {V K : Type*} [Finite V] [CommRing K]
    [IsReduced K] [Nontrivial K] {G : SimpleGraph V} (hα : G.indepNum ≤ 2) {n : ℕ} (hn : 3 ≤ n)
    (hemb : Nonempty (graphG1 ↪g G) ∨ Nonempty (graphG2 ↪g G)) :
    ∃ a : V →₀ ℕ,
      IsZeroCriticalExponent ((G.edgeIdeal K) ^ n) a ∧ a.sum (fun _ c ↦ c) = 2 * n - 1 := by
  rcases hemb with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
  · exact exists_isZeroCriticalExponent_of_paw_backbone hα hn (v₀ := f 0) (v₁ := f 1) (v₂ := f 2)
      (v₃ := f 3) (f.map_rel_iff.mpr (by decide)) (f.map_rel_iff.mpr (by decide))
      (f.map_rel_iff.mpr (by decide)) (f.map_rel_iff.mpr (by decide))
      (f.injective.ne (by decide)) (fun h ↦ absurd (f.map_rel_iff.mp h) (by decide))
  · exact exists_isZeroCriticalExponent_of_paw_backbone hα hn (v₀ := f 0) (v₁ := f 1) (v₂ := f 2)
      (v₃ := f 3) (f.map_rel_iff.mpr (by decide)) (f.map_rel_iff.mpr (by decide))
      (f.map_rel_iff.mpr (by decide)) (f.map_rel_iff.mpr (by decide))
      (f.injective.ne (by decide)) (fun h ↦ absurd (f.map_rel_iff.mp h) (by decide))

end Lemma25

section Proposition28AndCorollary29

private lemma walk_evenEdges_subset_edgeSet {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) {e : Sym2 V}, e ∈ p.evenEdges → e ∈ G.edgeSet
  | _, _, .nil, _, he => by simp at he
  | _, _, .cons _ .nil, _, he => by simp at he
  | _, _, .cons _ (.cons h₂ p), _, he =>
    (Multiset.mem_cons.mp he).elim (fun h ↦ h ▸ h₂) (walk_evenEdges_subset_edgeSet p)

private lemma exists_closed_odd_walk_of_isZeroCriticalExponent {V K : Type*} [CommRing K]
    [Nontrivial K] {G : SimpleGraph V} {n ord : ℕ}
    {es : Multiset (Sym2 V)} (hes : ∀ e ∈ es, e ∈ G.edgeSet) (hcard : es.card = ord)
    {r : V →₀ ℕ} (hrsqf : ∀ v, r v ≤ 1)
    (hnot : monomial (edgeMultisetExponent es + r) (1 : K) ∉ (G.edgeIdeal K) ^ (ord + 1))
    (hsucc : ord + 1 ≤ n)
    (hall : ∀ v : V, ∃ k : ℕ,
      monomial (edgeMultisetExponent es + r + Finsupp.single v k) (1 : K) ∈ (G.edgeIdeal K) ^ n)
    {x : V} (hx : x ∈ r.support) :
    ∃ p : G.Walk x x, Odd p.length ∧ p.evenEdges ≤ es := by
  obtain ⟨k, hk⟩ := hall x
  have hmem : monomial (edgeMultisetExponent es + (r + Finsupp.single x k)) (1 : K) ∈
      (G.edgeIdeal K) ^ (es.card + 1) := by
    rw [hcard, ← add_assoc]
    exact Ideal.pow_le_pow_right hsucc hk
  obtain ⟨w, y, p, hwy, hodd, heven⟩ := exists_odd_walk_of_edge_mul_mem_edgeIdeal_pow hes hmem
  have hne_contra : w ≠ y → False := fun hne ↦ by
    have hle := single_add_single_le_of_add_single_le hne
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hx)) hwy
    have haug := edge_mul_add_mem_edgeIdeal_pow_of_odd_walk (R := K) hes p hodd heven
    rw [hcard, add_assoc] at haug
    exact hnot (monomial_one_mem_of_le (add_le_add_right hle _) haug)
  have hwy_eq : w = y := by_contra hne_contra
  subst hwy_eq
  have hwx : w = x := by_contra fun hne ↦ by
    have h1 := hwy w; have h2 := hrsqf w
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, add_zero]
      at h1; omega
  subst hwx; exact ⟨p, hodd, heven⟩

private lemma walk_evenEdges_concat {V : Type*} {G : SimpleGraph V} :
    ∀ {u v w : V} (p : G.Walk u v) (h : G.Adj v w),
      (Even p.length → (p.concat h).evenEdges = p.evenEdges) ∧
        (Odd p.length → (p.concat h).evenEdges = s(v, w) ::ₘ p.evenEdges)
  | _, _, _, .nil, _ => ⟨fun _ ↦ rfl, fun hodd ↦ by simp at hodd⟩
  | _, _, _, .cons _ .nil, _ => ⟨fun heven ↦ by simp at heven, fun _ ↦ rfl⟩
  | _, _, _, .cons _ (.cons _ p), h => by
    have ih := walk_evenEdges_concat p h
    refine ⟨fun heven ↦ ?_, fun hodd ↦ ?_⟩
    · simp only [Walk.length_cons] at heven; obtain ⟨k, hk⟩ := heven; simp [ih.1 ⟨k - 1, by omega⟩]
    · simp only [Walk.length_cons] at hodd; obtain ⟨k, hk⟩ := hodd
      simp [ih.2 ⟨k - 1, by omega⟩, Multiset.cons_swap]

private lemma walk_length_eq_two_mul_evenEdges_card_add_one {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v), Odd p.length → p.length = 2 * p.evenEdges.card + 1
  | _, _, .nil, hodd => by simp at hodd
  | _, _, .cons _ .nil, _ => by simp
  | _, _, .cons _ (.cons _ p), hodd => by
    simp only [Walk.length_cons] at hodd; obtain ⟨k, hk⟩ := hodd
    have ih := walk_length_eq_two_mul_evenEdges_card_add_one p ⟨k - 1, by omega⟩
    simp only [Walk.length_cons, Walk.evenEdges_cons_cons, Multiset.card_cons]; omega

private lemma exists_first_evenEdge_split {V : Type*} {G : SimpleGraph V}
    (S : Multiset (Sym2 V)) :
    ∀ {x z : V} (p : G.Walk x z), Odd p.length → (∃ e ∈ p.evenEdges, e ∈ S) →
      ∃ (a b c : V) (q₁ : G.Walk x a) (_ : G.Adj a b) (_ : G.Adj b c) (q₂ : G.Walk c z),
        Even q₁.length ∧ Odd q₂.length ∧ Disjoint q₁.evenEdges S ∧ s(b, c) ∈ S ∧
          q₁.evenEdges + {s(b, c)} + q₂.evenEdges = p.evenEdges
  | _, _, .nil, hodd, _ => by simp at hodd
  | _, _, .cons _ .nil, _, ⟨e, he, _⟩ => by simp at he
  | x, z, .cons (v := v) h₁ (.cons (v := w) h₂ q), hodd, hex => by
    classical
    have hq_odd : Odd q.length := by
      simp only [Walk.length_cons] at hodd; obtain ⟨k, hk⟩ := hodd; exact ⟨k - 1, by omega⟩
    by_cases hvw : s(v, w) ∈ S
    · exact ⟨x, v, w, .nil, h₁, h₂, q, Even.zero, hq_odd, Multiset.zero_disjoint _, hvw, by simp⟩
    · have hex' : ∃ e ∈ q.evenEdges, e ∈ S := by
        obtain ⟨e, he, heS⟩ := hex
        rw [Walk.evenEdges_cons_cons, Multiset.mem_cons] at he
        exact ⟨e, he.resolve_left fun heq ↦ hvw (heq ▸ heS), heS⟩
      obtain ⟨a, b, c, q₁', h₁', h₂', q₂, hq₁'_even, hq₂_odd, hdisj', hbcS, heq⟩ :=
        exists_first_evenEdge_split S q hq_odd hex'
      refine ⟨a, b, c, .cons h₁ (.cons h₂ q₁'), h₁', h₂', q₂, ?_, hq₂_odd, ?_, hbcS, ?_⟩
      · simpa only [Walk.length_cons, Nat.even_add_one, not_not] using hq₁'_even
      · rw [Walk.evenEdges_cons_cons, Multiset.disjoint_cons_left]; exact ⟨hvw, hdisj'⟩
      · rw [Walk.evenEdges_cons_cons, Walk.evenEdges_cons_cons, ← heq]
        simp only [← Multiset.singleton_add]; ac_rfl

private lemma multiset_add_le_of_disjoint {α : Type*}
    {A B E : Multiset α} (hA : A ≤ E) (hB : B ≤ E) (hdisj : Disjoint A B) : A + B ≤ E := by
  classical
  rw [Multiset.le_iff_count] at hA hB ⊢
  intro a; rw [Multiset.count_add]
  by_cases ha : a ∈ A
  · rw [Multiset.count_eq_zero.mpr (Multiset.disjoint_left.mp hdisj ha), add_zero]; exact hA a
  · rw [Multiset.count_eq_zero.mpr ha, zero_add]; exact hB a

private noncomputable def walkVerts {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V}, G.Walk u v → V →₀ ℕ
  | _, _, .nil => 0
  | u, _, .cons _ q => Finsupp.single u 1 + walkVerts q

private lemma walkVerts_append {V : Type*} {G : SimpleGraph V} :
    ∀ {u v w : V} (p : G.Walk u v) (q : G.Walk v w),
      walkVerts (p.append q) = walkVerts p + walkVerts q
  | _, _, _, .nil, q => by simp [walkVerts]
  | u, _, _, .cons h p, q => by
    simp only [Walk.cons_append, walkVerts, walkVerts_append p q, add_assoc]

private lemma walkVerts_rotate {V : Type*} {G : SimpleGraph V} [DecidableEq V] {x : V}
    (p : G.Walk x x) {w : V} (hw : w ∈ p.support) :
    walkVerts (p.rotate w hw) = walkVerts p := by
  change walkVerts ((p.dropUntil w hw).append (p.takeUntil w hw)) = walkVerts p
  rw [walkVerts_append, add_comm, ← walkVerts_append, p.take_spec hw]

private lemma edgeMultisetExponent_evenEdges_add_single_eq_walkVerts {V : Type*}
    {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v), Odd p.length →
      edgeMultisetExponent p.evenEdges + Finsupp.single u 1 = walkVerts p
  | _, _, .nil, hodd => by simp at hodd
  | u, _, .cons _ .nil, _ => by simp [walkVerts]
  | u, _, .cons _ (.cons (u := a) (v := b) _ q), hodd => by
    simp only [Walk.length_cons] at hodd; obtain ⟨k, hk⟩ := hodd
    have ih := edgeMultisetExponent_evenEdges_add_single_eq_walkVerts q ⟨k - 1, by omega⟩
    rw [Walk.evenEdges_cons_cons, edgeMultisetExponent_cons, edgeSym2Exponent_mk, walkVerts,
      walkVerts, ← ih]; ac_rfl

/-- **Proposition 2.8 (sharp repaired version with `ℓ(C₁) + ℓ(C₂) ≤ 2n`)**: if every two odd
cycles of `G` with `c₁.length + c₂.length ≤ 2 * n` are adjacent, then every good decomposition
`a = m + r` of a `0`-th critical exponent `a` of `(G.edgeIdeal K) ^ n` satisfies `|r| ≤ 1`. -/
theorem sum_rem_le_one_of_forall_areAdjacentCycles {V K : Type*} [CommRing K] [IsReduced K]
    [Nontrivial K] {G : SimpleGraph V} {n : ℕ}
    (hcyc : ∀ (u₁ : V) (c₁ : G.Walk u₁ u₁) (u₂ : V) (c₂ : G.Walk u₂ u₂),
      c₁.IsCycle → Odd c₁.length → c₂.IsCycle → Odd c₂.length →
        c₁.length + c₂.length ≤ 2 * n → AreAdjacentCycles c₁ c₂)
    {a m r : V →₀ ℕ} (ha : IsZeroCriticalExponent ((G.edgeIdeal K) ^ n) a)
    (hgood : IsGoodDecomposition (G.edgeIdeal K) a m r) :
    r.sum (fun _ c ↦ c) ≤ 1 := by
  classical
  by_contra hgt
  have h2 : 2 ≤ r.sum (fun _ c ↦ c) := by omega
  obtain ⟨hord, hrsqf, _⟩ :=
    isSquarefree_of_isGoodDecomposition_isZeroCriticalExponent ha hgood
  set ord := monomialOrder (G.edgeIdeal K) a
  obtain ⟨rfl, hmmin⟩ := hgood
  obtain ⟨E, hcard, hE, rfl⟩ := (mem_minimalMonomialExponents_edgeIdeal_pow_iff (R := K)).mp hmmin
  have hnot_succ : monomial (edgeMultisetExponent E + r) (1 : K) ∉
      (G.edgeIdeal K) ^ (ord + 1) := by
    rw [monomial_mem_pow_iff_le_monomialOrder (G.edgeIdeal_le_idealOfVars_self (R := K))]; omega
  obtain ⟨_, hall⟩ :=
    (isZeroCriticalExponent_iff ((G.edgeIdeal_isMonomialIdeal (R := K)).pow n)).mp ha
  have hcard_ge2 : 2 ≤ r.support.card := by
    by_contra hlt
    have hle1 : r.sum (fun _ c ↦ c) ≤ r.support.card := by
      calc r.sum (fun _ c ↦ c) = ∑ v ∈ r.support, r v := rfl
        _ ≤ ∑ _v ∈ r.support, 1 := Finset.sum_le_sum fun v _ ↦ hrsqf v
        _ = r.support.card := by simp
    omega
  obtain ⟨s2, hs2sub, hs2card⟩ := Finset.exists_subset_card_eq hcard_ge2
  obtain ⟨x, y, hxy, hs2eq⟩ := Finset.card_eq_two.mp hs2card
  have hx : x ∈ r.support := hs2sub (by rw [hs2eq]; simp)
  have hy : y ∈ r.support := hs2sub (by rw [hs2eq]; simp)
  have hxy_le : Finsupp.single x 1 + Finsupp.single y 1 ≤ r := single_add_single_le_of_ne hxy
    (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hx))
    (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hy))
  obtain ⟨p₁, hp₁_odd, hp₁_le⟩ := exists_closed_odd_walk_of_isZeroCriticalExponent hE hcard hrsqf
    hnot_succ (by omega) hall hx
  obtain ⟨p₂, hp₂_odd, hp₂_le⟩ := exists_closed_odd_walk_of_isZeroCriticalExponent hE hcard hrsqf
    hnot_succ (by omega) hall hy
  have hreplace : ∀ (A_old B_new : Multiset (Sym2 V)), A_old ≤ E →
      (∀ e ∈ B_new, e ∈ G.edgeSet) → B_new.card = A_old.card + 1 →
      edgeMultisetExponent B_new =
        edgeMultisetExponent A_old + Finsupp.single x 1 + Finsupp.single y 1 → False := by
    intro A_old B_new hA hB hBcard hBexp
    let E' := (E - A_old) + B_new
    have hE'card : E'.card = ord + 1 := by
      have := Multiset.card_le_card hA
      rw [Multiset.card_add, Multiset.card_sub hA, hBcard, hcard]; omega
    have hE'exp : edgeMultisetExponent E' =
        edgeMultisetExponent E + (Finsupp.single x 1 + Finsupp.single y 1) := by
      simp only [E', edgeMultisetExponent_add, hBexp]
      rw [← add_assoc, ← add_assoc, ← edgeMultisetExponent_add, Multiset.sub_add_cancel hA,
        add_assoc]
    have hE'mem : ∀ e ∈ E', e ∈ G.edgeSet := fun e he ↦ (Multiset.mem_add.mp he).elim
      (fun h ↦ hE e (Multiset.mem_of_le (Multiset.sub_le_self E A_old) h)) (hB e)
    have hmem' := hE'card ▸ monomial_edgeMultisetExponent_mem_edgeIdeal_pow (R := K) hE'mem
    rw [hE'exp] at hmem'
    exact hnot_succ (monomial_one_mem_of_le (add_le_add_right hxy_le _) hmem')
  by_cases hdisj : Disjoint p₁.evenEdges p₂.evenEdges
  · have hsum_le : p₁.evenEdges + p₂.evenEdges ≤ E :=
      multiset_add_le_of_disjoint hp₁_le hp₂_le hdisj
    have hcard_le : p₁.evenEdges.card + p₂.evenEdges.card ≤ ord := by
      simpa [Multiset.card_add, hcard] using Multiset.card_le_card hsum_le
    have hlen₁ := walk_length_eq_two_mul_evenEdges_card_add_one p₁ hp₁_odd
    have hlen₂ := walk_length_eq_two_mul_evenEdges_card_add_one p₂ hp₂_odd
    obtain ⟨v₁, c₁, hc₁, hc₁_odd, hc₁_le, hc₁_supp⟩ := p₁.exists_isCycle_odd_length_le hp₁_odd
    obtain ⟨v₂, c₂, hc₂, hc₂_odd, hc₂_le, hc₂_supp⟩ := p₂.exists_isCycle_odd_length_le hp₂_odd
    have hsum_cyc : c₁.length + c₂.length ≤ 2 * n := by omega
    obtain ⟨w₁, hw₁c, w₂, hw₂c, hadj⟩ := hcyc v₁ c₁ v₂ c₂ hc₁ hc₁_odd hc₂ hc₂_odd hsum_cyc
    have hw₁ : w₁ ∈ p₁.support := hc₁_supp w₁ hw₁c
    have hw₂ : w₂ ∈ p₂.support := hc₂_supp w₂ hw₂c
    let p₁' := p₁.rotate w₁ hw₁
    let p₂' := p₂.rotate w₂ hw₂
    have hp₁'_odd : Odd p₁'.length := (p₁.length_rotate w₁ hw₁).symm ▸ hp₁_odd
    have hp₂'_odd : Odd p₂'.length := (p₂.length_rotate w₂ hw₂).symm ▸ hp₂_odd
    have hcard₁' : p₁'.evenEdges.card = p₁.evenEdges.card := by
      have h1 := walk_length_eq_two_mul_evenEdges_card_add_one p₁' hp₁'_odd
      rw [p₁.length_rotate w₁ hw₁, hlen₁] at h1; omega
    have hcard₂' : p₂'.evenEdges.card = p₂.evenEdges.card := by
      have h2 := walk_length_eq_two_mul_evenEdges_card_add_one p₂' hp₂'_odd
      rw [p₂.length_rotate w₂ hw₂, hlen₂] at h2; omega
    have hverts₁ : edgeMultisetExponent p₁'.evenEdges + Finsupp.single w₁ 1 =
        edgeMultisetExponent p₁.evenEdges + Finsupp.single x 1 := by
      rw [edgeMultisetExponent_evenEdges_add_single_eq_walkVerts p₁' hp₁'_odd,
        walkVerts_rotate p₁ hw₁,
        ← edgeMultisetExponent_evenEdges_add_single_eq_walkVerts p₁ hp₁_odd]
    have hverts₂ : edgeMultisetExponent p₂'.evenEdges + Finsupp.single w₂ 1 =
        edgeMultisetExponent p₂.evenEdges + Finsupp.single y 1 := by
      rw [edgeMultisetExponent_evenEdges_add_single_eq_walkVerts p₂' hp₂'_odd,
        walkVerts_rotate p₂ hw₂,
        ← edgeMultisetExponent_evenEdges_add_single_eq_walkVerts p₂ hp₂_odd]
    rcases hadj with rfl | hw₁₂
    · refine hreplace (p₁.evenEdges + p₂.evenEdges) (p₁'.evenEdges + p₂'.oddEdges) hsum_le
        (fun e he ↦ (Multiset.mem_add.mp he).elim
          (walk_evenEdges_subset_edgeSet p₁') p₂'.oddEdges_subset_edgeSet) ?_ ?_
      · rw [Multiset.card_add, Multiset.card_add, p₂'.oddEdges_card_of_odd hp₂'_odd, hcard₁',
          hcard₂']; omega
      · rw [edgeMultisetExponent_add, p₂'.edgeMultisetExponent_oddEdges_of_odd hp₂'_odd,
          edgeMultisetExponent_add]
        have h1 : (edgeMultisetExponent p₁'.evenEdges + Finsupp.single w₁ 1) +
            (edgeMultisetExponent p₂'.evenEdges + Finsupp.single w₁ 1) =
            (edgeMultisetExponent p₁.evenEdges + Finsupp.single x 1) +
            (edgeMultisetExponent p₂.evenEdges + Finsupp.single y 1) := by rw [hverts₁, hverts₂]
        calc edgeMultisetExponent p₁'.evenEdges +
              (edgeMultisetExponent p₂'.evenEdges + Finsupp.single w₁ 1 + Finsupp.single w₁ 1)
            = (edgeMultisetExponent p₁'.evenEdges + Finsupp.single w₁ 1) +
                (edgeMultisetExponent p₂'.evenEdges + Finsupp.single w₁ 1) := by ac_rfl
          _ = edgeMultisetExponent p₁.evenEdges + edgeMultisetExponent p₂.evenEdges +
                Finsupp.single x 1 + Finsupp.single y 1 := by rw [h1]; ac_rfl
    · refine hreplace (p₁.evenEdges + p₂.evenEdges)
        (s(w₁, w₂) ::ₘ (p₁'.evenEdges + p₂'.evenEdges)) hsum_le (fun e he ↦ ?_) ?_ ?_
      · rcases Multiset.mem_cons.mp he with rfl | he'
        · exact hw₁₂
        · exact (Multiset.mem_add.mp he').elim
            (walk_evenEdges_subset_edgeSet p₁') (walk_evenEdges_subset_edgeSet p₂')
      · rw [Multiset.card_cons, Multiset.card_add, Multiset.card_add, hcard₁', hcard₂']
      · rw [edgeMultisetExponent_cons, edgeSym2Exponent_mk, edgeMultisetExponent_add,
          edgeMultisetExponent_add]
        have h1 : (edgeMultisetExponent p₁'.evenEdges + Finsupp.single w₁ 1) +
            (edgeMultisetExponent p₂'.evenEdges + Finsupp.single w₂ 1) =
            (edgeMultisetExponent p₁.evenEdges + Finsupp.single x 1) +
            (edgeMultisetExponent p₂.evenEdges + Finsupp.single y 1) := by rw [hverts₁, hverts₂]
        calc Finsupp.single w₁ 1 + Finsupp.single w₂ 1 +
              (edgeMultisetExponent p₁'.evenEdges + edgeMultisetExponent p₂'.evenEdges)
            = (edgeMultisetExponent p₁'.evenEdges + Finsupp.single w₁ 1) +
                (edgeMultisetExponent p₂'.evenEdges + Finsupp.single w₂ 1) := by ac_rfl
          _ = edgeMultisetExponent p₁.evenEdges + edgeMultisetExponent p₂.evenEdges +
                Finsupp.single x 1 + Finsupp.single y 1 := by rw [h1]; ac_rfl
  · have hex : ∃ e ∈ p₁.evenEdges, e ∈ p₂.evenEdges := by
      by_contra hnone; push Not at hnone
      exact hdisj (Multiset.disjoint_left.mpr fun {e} he ↦ hnone e he)
    obtain ⟨e, he₁, he₂⟩ := hex
    obtain ⟨a, b, c, q₁, h₁, _, _, hq₁_even, _, hdisj₁, hbc_mem, hp₁_eq⟩ :=
      exists_first_evenEdge_split p₂.evenEdges p₁ hp₁_odd ⟨e, he₁, he₂⟩
    let P₁ : G.Walk x b := q₁.concat h₁
    have hP₁_odd : Odd P₁.length := by
      obtain ⟨k, hk⟩ := hq₁_even
      exact ⟨k, by simp only [P₁, Walk.length_concat, hk, two_mul]⟩
    have hP₁_even : P₁.evenEdges = q₁.evenEdges := (walk_evenEdges_concat q₁ h₁).1 hq₁_even
    have hP₁_le : P₁.evenEdges ≤ E := by
      rw [hP₁_even]
      exact le_trans (by rw [← hp₁_eq]; exact le_self_add.trans le_self_add) hp₁_le
    have hP₁_disj : Disjoint P₁.evenEdges p₂.evenEdges := hP₁_even ▸ hdisj₁
    obtain ⟨a', b', c', r₁, h₁', _, r₂, hr₁_even, hr₂_odd, _, hbc'_mem, hp₂_eq⟩ :=
      exists_first_evenEdge_split {s(b, c)} p₂ hp₂_odd
        ⟨s(b, c), hbc_mem, Multiset.mem_singleton_self _⟩
    have hbc'_eq : s(b', c') = s(b, c) := Multiset.mem_singleton.mp hbc'_mem
    have hP₂ : ∃ P₂ : G.Walk y c, Odd P₂.length ∧ P₂.evenEdges + {s(b, c)} ≤ p₂.evenEdges := by
      rcases Sym2.eq_iff.mp hbc'_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨r₂.reverse, by simpa using hr₂_odd, ?_⟩
        rw [r₂.reverse_evenEdges_of_odd hr₂_odd, ← hp₂_eq]
        calc r₂.evenEdges + {s(b', c')}
            ≤ r₁.evenEdges + (r₂.evenEdges + {s(b', c')}) := le_add_self
          _ = r₁.evenEdges + {s(b', c')} + r₂.evenEdges := by ac_rfl
      · refine ⟨r₁.concat h₁',
          let ⟨k, hk⟩ := hr₁_even; ⟨k, by rw [Walk.length_concat, hk, two_mul]⟩, ?_⟩
        rw [(walk_evenEdges_concat r₁ h₁').1 hr₁_even, ← hp₂_eq, Sym2.eq_swap]
        exact le_self_add
    obtain ⟨P₂, hP₂_odd, hP₂_le⟩ := hP₂
    let A := P₁.evenEdges
    let B := P₂.evenEdges + {s(b, c)}
    have hB_le : B ≤ E := hP₂_le.trans hp₂_le
    have hAB_disj : Disjoint A B :=
      Multiset.disjoint_left.mpr fun {e} heA heB ↦
        Multiset.disjoint_left.mp hP₁_disj heA (Multiset.mem_of_le hP₂_le heB)
    have hAB_le : A + B ≤ E := multiset_add_le_of_disjoint hP₁_le hB_le hAB_disj
    refine hreplace (A + B) (P₁.oddEdges + P₂.oddEdges) hAB_le
      (fun e he ↦ (Multiset.mem_add.mp he).elim P₁.oddEdges_subset_edgeSet
        P₂.oddEdges_subset_edgeSet) ?_ ?_
    · rw [Multiset.card_add, Multiset.card_add, Multiset.card_add, Multiset.card_singleton,
        P₁.oddEdges_card_of_odd hP₁_odd, P₂.oddEdges_card_of_odd hP₂_odd]
      change P₁.evenEdges.card + 1 + (P₂.evenEdges.card + 1) =
        P₁.evenEdges.card + (P₂.evenEdges.card + 1) + 1
      omega
    · rw [edgeMultisetExponent_add, P₁.edgeMultisetExponent_oddEdges_of_odd hP₁_odd,
        P₂.edgeMultisetExponent_oddEdges_of_odd hP₂_odd, edgeMultisetExponent_add,
        edgeMultisetExponent_add, edgeMultisetExponent_singleton, edgeSym2Exponent_mk]
      dsimp [A, B]; ac_rfl

/-- **Proposition 2.8 / Corollary 2.9 (sharp repaired version with `ℓ(C₁) + ℓ(C₂) ≤ 2n`)**: if
every two odd cycles of `G` with `c₁.length + c₂.length ≤ 2 * n` are adjacent, then every `0`-th
critical exponent `a` of `(G.edgeIdeal K) ^ n` has `|a| ≤ 2 * n - 1`. -/
theorem sum_le_two_mul_sub_one_of_forall_areAdjacentCycles {V K : Type*} [CommRing K]
    [IsReduced K] [Nontrivial K] {G : SimpleGraph V} {n : ℕ}
    (hcyc : ∀ (u₁ : V) (c₁ : G.Walk u₁ u₁) (u₂ : V) (c₂ : G.Walk u₂ u₂),
      c₁.IsCycle → Odd c₁.length → c₂.IsCycle → Odd c₂.length →
        c₁.length + c₂.length ≤ 2 * n → AreAdjacentCycles c₁ c₂)
    {a : V →₀ ℕ} (ha : IsZeroCriticalExponent ((G.edgeIdeal K) ^ n) a) :
    a.sum (fun _ c ↦ c) ≤ 2 * n - 1 := by
  obtain ⟨m, r, hgood⟩ := exists_isGoodDecomposition (G.edgeIdeal_le_idealOfVars_self (R := K)) a
  have hord := monomialOrder_lt_of_isZeroCriticalExponent
    (G.edgeIdeal_isMonomialIdeal (R := K)) (G.edgeIdeal_le_idealOfVars_self (R := K)) ha
  have hr := sum_rem_le_one_of_forall_areAdjacentCycles hcyc ha hgood
  obtain ⟨rfl, hmmin⟩ := hgood
  obtain ⟨es, hcard, _, rfl⟩ := (mem_minimalMonomialExponents_edgeIdeal_pow_iff (R := K)).mp hmmin
  rw [deg_add, edgeMultisetExponent_sum_deg, hcard]; omega

/-- **Erratum witness for Proposition 2.8 / Corollary 2.9**: in `graphG3` with `n = 3`, the
un-repaired `ℓ(C₁) + ℓ(C₂) ≤ n` condition holds vacuously since every cycle has length `≥ 3`. -/
theorem graphG3_odd_cycles_le_three_areAdjacentCycles :
    ∀ (u₁ : Fin 7) (c₁ : graphG3.Walk u₁ u₁) (u₂ : Fin 7) (c₂ : graphG3.Walk u₂ u₂),
      c₁.IsCycle → Odd c₁.length → c₂.IsCycle → Odd c₂.length →
        c₁.length + c₂.length ≤ 3 → AreAdjacentCycles c₁ c₂ := by
  intro _ c₁ _ c₂ hc₁ _ hc₂ _ hle
  have := hc₁.three_le_length; have := hc₂.three_le_length; omega

end Proposition28AndCorollary29

section Proposition210

/-- **Proposition 2.10**: if `[Finite V]`, `G.indepNum ≤ 2`, `HasNonAdjacentOddCycles G`, and
`3 ≤ n`, then `(G.edgeIdeal K) ^ n` admits a `0`-th critical exponent of degree `2 * n`. -/
theorem exists_isZeroCriticalExponent_two_mul_of_hasNonAdjacentOddCycles {V K : Type*} [Finite V]
    [CommRing K] [IsReduced K] [Nontrivial K] {G : SimpleGraph V} (hα : G.indepNum ≤ 2)
    (hnc : HasNonAdjacentOddCycles G) {n : ℕ} (hn : 3 ≤ n) :
    ∃ a : V →₀ ℕ,
      IsZeroCriticalExponent ((G.edgeIdeal K) ^ n) a ∧ a.sum (fun _ c ↦ c) = 2 * n := by
  classical
  obtain ⟨v₁, v₂, v₃, v₄, v₅, v₆, h12, h23, h13, h45, h56, h46, hdisj⟩ :=
    exists_nonAdjacent_triangles_of_indepNum_le_two hα hnc
  let L : Set V := {v₁, v₂, v₃}
  let R : Set V := {v₄, v₅, v₆}
  have hd : ∀ x ∈ L, ∀ y ∈ R, x ≠ y ∧ ¬ G.Adj x y := hdisj
  let a : V →₀ ℕ := Finsupp.single v₁ (n - 2) + Finsupp.single v₂ (n - 2) +
    Finsupp.single v₃ 1 + Finsupp.single v₄ 1 + Finsupp.single v₅ 1 + Finsupp.single v₆ 1
  have hadeg : a.sum (fun _ c ↦ c) = 2 * n := by
    simp only [a, deg_add, Finsupp.sum_single_index]; omega
  refine ⟨a, (isZeroCriticalExponent_iff ((G.edgeIdeal_isMonomialIdeal (R := K)).pow n)).mpr
    ⟨fun hmem ↦ ?_, fun i ↦ ⟨1, ?_⟩⟩, hadeg⟩
  · obtain ⟨es, hcard, hes, hle⟩ := (monomial_mem_edgeIdeal_pow_iff (R := K)).mp hmem
    let w₁ : (V →₀ ℕ) → ℕ := fun f ↦ f v₁ + f v₂ + f v₃
    let w₂ : (V →₀ ℕ) → ℕ := fun f ↦ f v₄ + f v₅ + f v₆
    have hsplit : ∀ e ∈ es, (w₁ (edgeSym2Exponent e) = 2 ∧ w₂ (edgeSym2Exponent e) = 0) ∨
        (w₁ (edgeSym2Exponent e) = 0 ∧ w₂ (edgeSym2Exponent e) = 2) := fun e he ↦ by
      refine Sym2.ind (fun u w hadj huw ↦ ?_) e (hes e he)
        ((edgeSym2Exponent_le_of_mem_edgeMultisetExponent he).trans hle)
      rw [mem_edgeSet] at hadj
      have ha_mem : ∀ z : V, 1 ≤ a z → z ∈ L ∨ z ∈ R := fun z hz ↦ by
        by_contra hnot; simp only [not_or, L, R, Set.mem_insert_iff, Set.mem_singleton_iff] at hnot
        simp only [a, Finsupp.add_apply, Finsupp.single_eq_of_ne hnot.1.1,
          Finsupp.single_eq_of_ne hnot.1.2.1, Finsupp.single_eq_of_ne hnot.1.2.2,
          Finsupp.single_eq_of_ne hnot.2.1, Finsupp.single_eq_of_ne hnot.2.2.1,
          Finsupp.single_eq_of_ne hnot.2.2.2] at hz; omega
      have hu1 : 1 ≤ a u := by have := huw u; simp [edgeSym2Exponent_mk] at this; omega
      have hw1 : 1 ≤ a w := by have := huw w; simp [edgeSym2Exponent_mk] at this; omega
      have hL1 (z) (hz : z ∈ L) : w₁ (Finsupp.single z 1) = 1 := by
        rcases hz with rfl | rfl | rfl <;>
          simp [w₁, h12.ne, h13.ne, h23.ne, h12.ne.symm, h13.ne.symm, h23.ne.symm]
      have hL2 (z) (hz : z ∈ L) : w₂ (Finsupp.single z 1) = 0 := by
        simp [w₂, (hd z hz v₄ (by simp [R])).1, (hd z hz v₅ (by simp [R])).1,
          (hd z hz v₆ (by simp [R])).1]
      have hR1 (z) (hz : z ∈ R) : w₁ (Finsupp.single z 1) = 0 := by
        simp [w₁, (hd v₁ (by simp [L]) z hz).1.symm, (hd v₂ (by simp [L]) z hz).1.symm,
          (hd v₃ (by simp [L]) z hz).1.symm]
      have hR2 (z) (hz : z ∈ R) : w₂ (Finsupp.single z 1) = 1 := by
        rcases hz with rfl | rfl | rfl <;>
          simp [w₂, h45.ne, h46.ne, h56.ne, h45.ne.symm, h46.ne.symm, h56.ne.symm]
      have w1_add (f g : V →₀ ℕ) : w₁ (f + g) = w₁ f + w₁ g := by simp [w₁]; omega
      have w2_add (f g : V →₀ ℕ) : w₂ (f + g) = w₂ f + w₂ g := by simp [w₂]; omega
      rcases ha_mem u hu1 with huL | huR <;> rcases ha_mem w hw1 with hwL | hwR
      · rw [edgeSym2Exponent_mk, w1_add, w2_add, hL1 u huL, hL1 w hwL, hL2 u huL, hL2 w hwL]
        exact .inl ⟨rfl, rfl⟩
      · exact ((hd u huL w hwR).2 hadj).elim
      · exact ((hd w hwL u huR).2 hadj.symm).elim
      · rw [edgeSym2Exponent_mk, w1_add, w2_add, hR1 u huR, hR1 w hwR, hR2 u huR, hR2 w hwR]
        exact .inr ⟨rfl, rfl⟩
    have hcount : ∀ ms : Multiset (Sym2 V),
        (∀ e ∈ ms, (w₁ (edgeSym2Exponent e) = 2 ∧ w₂ (edgeSym2Exponent e) = 0) ∨
          (w₁ (edgeSym2Exponent e) = 0 ∧ w₂ (edgeSym2Exponent e) = 2)) →
        ∃ c₁ c₂ : ℕ, c₁ + c₂ = ms.card ∧
          w₁ (edgeMultisetExponent ms) = 2 * c₁ ∧ w₂ (edgeMultisetExponent ms) = 2 * c₂ := by
      intro ms
      induction ms using Multiset.induction_on with
      | empty => intro _; exact ⟨0, 0, rfl, by simp [w₁], by simp [w₂]⟩
      | cons e ms ih =>
        intro hms
        obtain ⟨c₁, c₂, h1, h2, h3⟩ := ih fun x hx ↦ hms x (Multiset.mem_cons_of_mem hx)
        have hadd1 : ∀ f g : V →₀ ℕ, w₁ (f + g) = w₁ f + w₁ g := fun f g ↦ by
          simp only [w₁, Finsupp.add_apply]; omega
        have hadd2 : ∀ f g : V →₀ ℕ, w₂ (f + g) = w₂ f + w₂ g := fun f g ↦ by
          simp only [w₂, Finsupp.add_apply]; omega
        rcases hms e (Multiset.mem_cons_self _ _) with ⟨he1, he2⟩ | ⟨he1, he2⟩
        · exact ⟨c₁ + 1, c₂, by simp [← h1]; omega,
            by rw [edgeMultisetExponent_cons, hadd1, he1, h2]; omega,
            by rw [edgeMultisetExponent_cons, hadd2, he2, h3, zero_add]⟩
        · exact ⟨c₁, c₂ + 1, by simp [← h1]; omega,
            by rw [edgeMultisetExponent_cons, hadd1, he1, h2]; omega,
            by rw [edgeMultisetExponent_cons, hadd2, he2, h3]; omega⟩
    obtain ⟨c₁, c₂, hc12, hw₁_eq, hw₂_eq⟩ := hcount es hsplit
    have hw₁_le : w₁ (edgeMultisetExponent es) ≤ w₁ a :=
      Nat.add_le_add (Nat.add_le_add (hle v₁) (hle v₂)) (hle v₃)
    have hw₂_le : w₂ (edgeMultisetExponent es) ≤ w₂ a :=
      Nat.add_le_add (Nat.add_le_add (hle v₄) (hle v₅)) (hle v₆)
    have hv1L : v₁ ∈ L := by simp [L]
    have hv2L : v₂ ∈ L := by simp [L]
    have hv3L : v₃ ∈ L := by simp [L]
    have hv4R : v₄ ∈ R := by simp [R]
    have hv5R : v₅ ∈ R := by simp [R]
    have hv6R : v₆ ∈ R := by simp [R]
    have hwa1 : w₁ a = 2 * n - 3 := by
      simp only [w₁, a, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne h12.ne, Finsupp.single_eq_of_ne h13.ne,
        Finsupp.single_eq_of_ne h12.ne.symm, Finsupp.single_eq_of_ne h23.ne,
        Finsupp.single_eq_of_ne h13.ne.symm, Finsupp.single_eq_of_ne h23.ne.symm,
        Finsupp.single_eq_of_ne (hd v₁ hv1L v₄ hv4R).1,
        Finsupp.single_eq_of_ne (hd v₁ hv1L v₅ hv5R).1,
        Finsupp.single_eq_of_ne (hd v₁ hv1L v₆ hv6R).1,
        Finsupp.single_eq_of_ne (hd v₂ hv2L v₄ hv4R).1,
        Finsupp.single_eq_of_ne (hd v₂ hv2L v₅ hv5R).1,
        Finsupp.single_eq_of_ne (hd v₂ hv2L v₆ hv6R).1,
        Finsupp.single_eq_of_ne (hd v₃ hv3L v₄ hv4R).1,
        Finsupp.single_eq_of_ne (hd v₃ hv3L v₅ hv5R).1,
        Finsupp.single_eq_of_ne (hd v₃ hv3L v₆ hv6R).1]; omega
    have hwa2 : w₂ a = 3 := by
      simp only [w₂, a, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (hd v₁ hv1L v₄ hv4R).1.symm,
        Finsupp.single_eq_of_ne (hd v₁ hv1L v₅ hv5R).1.symm,
        Finsupp.single_eq_of_ne (hd v₁ hv1L v₆ hv6R).1.symm,
        Finsupp.single_eq_of_ne (hd v₂ hv2L v₄ hv4R).1.symm,
        Finsupp.single_eq_of_ne (hd v₂ hv2L v₅ hv5R).1.symm,
        Finsupp.single_eq_of_ne (hd v₂ hv2L v₆ hv6R).1.symm,
        Finsupp.single_eq_of_ne (hd v₃ hv3L v₄ hv4R).1.symm,
        Finsupp.single_eq_of_ne (hd v₃ hv3L v₅ hv5R).1.symm,
        Finsupp.single_eq_of_ne (hd v₃ hv3L v₆ hv6R).1.symm,
        Finsupp.single_eq_of_ne h45.ne, Finsupp.single_eq_of_ne h46.ne,
        Finsupp.single_eq_of_ne h45.ne.symm, Finsupp.single_eq_of_ne h56.ne,
        Finsupp.single_eq_of_ne h46.ne.symm, Finsupp.single_eq_of_ne h56.ne.symm]; omega
    omega
  · have hs_add (x : V) : Finsupp.single x 1 + Finsupp.single x (n - 3) =
        Finsupp.single x (n - 2) := by
      rw [← Finsupp.single_add]; congr 1; omega
    by_cases hi1 : i = v₁
    · rw [hi1]
      refine monomial_mem_edgeIdeal_pow_of_two_add_rep h12 h13 h45 (k := n - 2) (by omega) ?_
      rw [smul_edgeSym2Exponent, edgeSym2Exponent_mk, edgeSym2Exponent_mk]
      exact (le_self_add : _ ≤ _ + Finsupp.single v₆ 1).trans_eq (by dsimp [a]; ac_rfl)
    · by_cases hi2 : i = v₂
      · rw [hi2]
        refine monomial_mem_edgeIdeal_pow_of_two_add_rep h12 h23 h45 (k := n - 2) (by omega) ?_
        rw [smul_edgeSym2Exponent, edgeSym2Exponent_mk, edgeSym2Exponent_mk]
        exact (le_self_add : _ ≤ _ + Finsupp.single v₆ 1).trans_eq (by dsimp [a]; ac_rfl)
      · by_cases hi3 : i = v₃
        · rw [hi3]
          refine monomial_mem_edgeIdeal_pow_of_three_add_rep h12 h13 h23 h45 (k := n - 3)
            (by omega) ?_
          rw [smul_edgeSym2Exponent, edgeSym2Exponent_mk, edgeSym2Exponent_mk,
            edgeSym2Exponent_mk]
          exact (le_self_add : _ ≤ _ + Finsupp.single v₆ 1).trans_eq
            (by dsimp [a]; rw [← hs_add v₁, ← hs_add v₂]; ac_rfl)
        · by_cases hi4 : i = v₄
          · rw [hi4]
            refine monomial_mem_edgeIdeal_pow_of_two_add_rep h12 h45 h46 (k := n - 2) (by omega) ?_
            rw [smul_edgeSym2Exponent, edgeSym2Exponent_mk, edgeSym2Exponent_mk]
            exact (le_self_add : _ ≤ _ + Finsupp.single v₃ 1).trans_eq (by dsimp [a]; ac_rfl)
          · by_cases hi5 : i = v₅
            · rw [hi5]
              refine monomial_mem_edgeIdeal_pow_of_two_add_rep h12 h45 h56 (k := n - 2)
                (by omega) ?_
              rw [smul_edgeSym2Exponent, edgeSym2Exponent_mk, edgeSym2Exponent_mk]
              exact (le_self_add : _ ≤ _ + Finsupp.single v₃ 1).trans_eq (by dsimp [a]; ac_rfl)
            · by_cases hi6 : i = v₆
              · rw [hi6]
                refine monomial_mem_edgeIdeal_pow_of_two_add_rep h12 h46 h56 (k := n - 2)
                  (by omega) ?_
                rw [smul_edgeSym2Exponent, edgeSym2Exponent_mk, edgeSym2Exponent_mk]
                exact (le_self_add : _ ≤ _ + Finsupp.single v₃ 1).trans_eq (by dsimp [a]; ac_rfl)
              · have h34 := hd v₃ (by simp [L]) v₄ (by simp [R])
                rcases adj_or_adj_of_indepNum_le_two hα h34.1 h34.2 hi3 hi4 with hiv3 | hiv4
                · refine monomial_mem_edgeIdeal_pow_of_two_add_rep h12 hiv3 h45 (k := n - 2)
                    (by omega) ?_
                  rw [smul_edgeSym2Exponent, edgeSym2Exponent_mk, edgeSym2Exponent_mk]
                  exact (le_self_add : _ ≤ _ + Finsupp.single v₆ 1).trans_eq (by dsimp [a]; ac_rfl)
                · refine monomial_mem_edgeIdeal_pow_of_two_add_rep h12 hiv4 h56 (k := n - 2)
                    (by omega) ?_
                  rw [smul_edgeSym2Exponent, edgeSym2Exponent_mk, edgeSym2Exponent_mk]
                  exact (le_self_add : _ ≤ _ + Finsupp.single v₃ 1).trans_eq (by dsimp [a]; ac_rfl)

/-- **Erratum witness for Proposition 2.8 / Corollary 2.9**: `(graphG3.edgeIdeal K) ^ 3` has a
`0`-th critical exponent of degree `6 = 2 * 3` whose good decomposition has remainder degree `2`. -/
theorem exists_isZeroCriticalExponent_graphG3_cube {K : Type*} [CommRing K] [IsReduced K]
    [Nontrivial K] :
    ∃ a m r : Fin 7 →₀ ℕ,
      IsZeroCriticalExponent ((graphG3.edgeIdeal K) ^ 3) a ∧
        IsGoodDecomposition (graphG3.edgeIdeal K) a m r ∧
        r.sum (fun _ c ↦ c) = 2 ∧ a.sum (fun _ c ↦ c) = 6 := by
  have hnc : HasNonAdjacentOddCycles graphG3 :=
    (hasNonAdjacentOddCycles_iff_exists_embedding_G3_G4_G5 graphG3_connected
      graphG3_indepNum.le).mpr (.inl ⟨(RelIso.refl _).toRelEmbedding⟩)
  obtain ⟨a, ha, hadeg⟩ := exists_isZeroCriticalExponent_two_mul_of_hasNonAdjacentOddCycles
    (K := K) graphG3_indepNum.le hnc (le_refl 3)
  obtain ⟨m, r, hgood⟩ :=
    exists_isGoodDecomposition (graphG3.edgeIdeal_le_idealOfVars_self (R := K)) a
  obtain ⟨_, hrsqf, hrind⟩ :=
    isSquarefree_of_isGoodDecomposition_isZeroCriticalExponent ha hgood
  obtain ⟨h_eq, hmmin⟩ := hgood
  obtain ⟨es, hcard, _, hm_eq⟩ :=
    (mem_minimalMonomialExponents_edgeIdeal_pow_iff (R := K)).mp hmmin
  have hmdeg : m.sum (fun _ c ↦ c) ≤ 4 := by
    rw [hm_eq, edgeMultisetExponent_sum_deg, hcard]; omega
  have hrdeg_le : r.sum (fun _ c ↦ c) ≤ 2 := by
    calc r.sum (fun _ c ↦ c) = ∑ v ∈ r.support, r v := rfl
      _ ≤ ∑ _v ∈ r.support, 1 := Finset.sum_le_sum fun v _ ↦ hrsqf v
      _ = r.support.card := by simp
      _ ≤ graphG3.indepNum := hrind.card_le_indepNum
      _ = 2 := graphG3_indepNum
  have hsum : a.sum (fun _ c ↦ c) = m.sum (fun _ c ↦ c) + r.sum (fun _ c ↦ c) := by
    rw [h_eq, deg_add]
  refine ⟨a, m, r, ha, ⟨h_eq, hmmin⟩, by omega, hadeg⟩

end Proposition210

end Papers.arxiv_2112_04844
