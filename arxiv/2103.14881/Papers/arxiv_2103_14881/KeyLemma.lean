module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "On the packing/covering
   conjecture of infinite matroids", arXiv:2103.14881, https://arxiv.org/abs/2103.14881, DOI:
   https://doi.org/10.1007/s11856-023-2595-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_14881.MixedAugmentingPath

/-!
# Proof of the Key Lemma (`§6`)

This module formalizes Section 6 (*Proof of the key-lemma*, lines 953–1063) together with Lemma
`\label{l: key-lemma}` (lines 700–703) of Attila Joó's paper *"On the Packing/Covering Conjecture
of Infinite Matroids"* (`arXiv:2103.14881`), proving all results under standard Lean axioms on top
of `Papers.arxiv_2103_14881.MixedAugmentingPath`.

## Main declarations

- `mixedExchangeReachable`: reachability cone $E(x, I)$ of ground elements reachable from $x$ by
  directed paths in the mixed auxiliary digraph $D(I)$, with `_def`,
  `mem_mixedExchangeReachable_iff`, `mixedExchangeReachable_subset_ground`,
  `mem_mixedExchangeReachable_self`, and `mem_mixedExchangeReachable_of_arc`.
- `mixedExchangeReachable_sdiff_closure_subset_left`, `mixedExchangeReachable_subset_closure`,
  `disjoint_range_mixedExchangeReachable`, `mixedExchangeReachable_inter_eq_of_superset`,
  `mixedExchangeReachable_fundCircuit_eq_of_inter_eq`,
  `mixedExchangeReachable_dual_fundCircuit_eq_of_inter_eq`,
  `mixedExchangeReachable_stabilize_step`, `mixedExchangeReachable_stabilize_of_le`:
  stabilization of reachability cones, `I`-intersections, fundamental circuits in `M`, fundamental
  cocircuits in `N✶`, and outgoing mixed exchange arcs.
- `exists_isNiceFeasible_duallySafe_mem_closure_of_hasStrongWaveCondition`: Joó's key spanning
  lemma.

## Source correspondence

In `main.tex`:
- `\label{p: nx no aug}` (L995–1001): `disjoint_range_mixedExchangeReachable`.
- Cor (L1002–1004), Prop (L1005–1007), `\label{circ subset}` (L1012–1015):
  `mixedExchangeReachable_inter_eq_of_superset`,
  `mixedExchangeReachable_fundCircuit_eq_of_inter_eq`, `mixedExchangeReachable_stabilize_step`.
- `\label{cor: cocircuit stabil}` (L1016–1021):
  `mixedExchangeReachable_dual_fundCircuit_eq_of_inter_eq`.
- `\label{l: stabilazing stuff}` (L977–1027): `mixedExchangeReachable_stabilize_of_le`.
- `\label{l: key-lemma}` (L700–703, L953–1063):
  `exists_isNiceFeasible_duallySafe_mem_closure_of_hasStrongWaveCondition`.

## Formalization Notes

- In `main.tex:967,970`, `X := E \ ⋃_n span_N(I_n)` and
  `y ∈ E \ X` are typographical slips for `X := E₀ \ ⋃_n N.closure (I n)` and `y ∈ E₀ \ X`.
- In `main.tex:1016`, `\label{cor: cocircuit stabil}` writes
  `y ∈ E(x, n) \ I_n`, meaning `y ∈ E(x, n) ∩ I_n ∩ E₁` (cf. `main.tex:983`).
-/

public section

namespace Papers.arxiv_2103_14881

open Set Function Matroid

/-! ### 1. Mixed Exchange Reachability Cones -/

section MixedReachability

variable {α : Type*} {M N : Matroid α} {E₀ E₁ I : Set α} {x y z : α}

/-- The reachability cone `E(x, I)` of elements of `M.E` reachable from `x` via directed walks in
`mixedExchangeArc M N E₀ E₁ I`. -/
def mixedExchangeReachable (M N : Matroid α) (E₀ E₁ I : Set α) (x : α) : Set α :=
  {y ∈ M.E | Relation.ReflTransGen (mixedExchangeArc M N E₀ E₁ I) x y}

/-- Definitional expansion of `mixedExchangeReachable`. -/
theorem mixedExchangeReachable_def (M N : Matroid α) (E₀ E₁ I : Set α) (x : α) :
    mixedExchangeReachable M N E₀ E₁ I x =
      {y ∈ M.E | Relation.ReflTransGen (mixedExchangeArc M N E₀ E₁ I) x y} := by
  rw [mixedExchangeReachable]

/-- Membership characterization for `mixedExchangeReachable`. -/
@[simp, grind =]
theorem mem_mixedExchangeReachable_iff :
    y ∈ mixedExchangeReachable M N E₀ E₁ I x ↔
      y ∈ M.E ∧ Relation.ReflTransGen (mixedExchangeArc M N E₀ E₁ I) x y := by
  rw [mixedExchangeReachable_def]; rfl

/-- `mixedExchangeReachable M N E₀ E₁ I x` is contained in `M.E`. -/
theorem mixedExchangeReachable_subset_ground (M N : Matroid α) (E₀ E₁ I : Set α) (x : α) :
    mixedExchangeReachable M N E₀ E₁ I x ⊆ M.E :=
  fun _ h ↦ (mem_mixedExchangeReachable_iff.mp h).1

/-- Every element `x ∈ M.E` lies in its own reachability cone. -/
theorem mem_mixedExchangeReachable_self (hx : x ∈ M.E) :
    x ∈ mixedExchangeReachable M N E₀ E₁ I x :=
  mem_mixedExchangeReachable_iff.mpr ⟨hx, .refl⟩

/-- `mixedExchangeReachable M N E₀ E₁ I x` is closed under outgoing `mixedExchangeArc` steps when
`M.E = N.E` and `I ⊆ M.E`. -/
theorem mem_mixedExchangeReachable_of_arc (hE : M.E = N.E) (hIE : I ⊆ M.E)
    (hy : y ∈ mixedExchangeReachable M N E₀ E₁ I x)
    (hyz : mixedExchangeArc M N E₀ E₁ I y z) :
    z ∈ mixedExchangeReachable M N E₀ E₁ I x :=
  mem_mixedExchangeReachable_iff.mpr
    ⟨hyz.right_mem_ground hE hIE, (mem_mixedExchangeReachable_iff.mp hy).2.tail hyz⟩

private lemma mem_closure_and_fundCircuit_eq_of_sdiff_subset {K : Matroid α} {I J : Set α}
    {e : α} (hIK : K.Indep I) (hJK : K.Indep J) (hecl : e ∈ K.closure I) (heI : e ∉ I)
    (hsub : K.fundCircuit e I \ {e} ⊆ J) :
    e ∈ K.closure J ∧ K.fundCircuit e J = K.fundCircuit e I := by
  have hC : K.IsCircuit (K.fundCircuit e I) := hIK.fundCircuit_isCircuit hecl heI
  have hCJ : K.fundCircuit e I ⊆ insert e J := fun z hz ↦
    (eq_or_ne z e).elim Or.inl fun hne ↦ Or.inr (hsub ⟨hz, hne⟩)
  exact ⟨K.closure_subset_closure hsub
      (hC.mem_closure_sdiff_singleton_of_mem (K.mem_fundCircuit e I)),
    (hC.eq_fundCircuit_of_subset hJK hCJ).symm⟩

private lemma exists_subset_of_finite_subset_iUnion_monotone {F : Set α} {A : ℕ → Set α}
    (hF : F.Finite) (hmono : Monotone A) (hsub : F ⊆ ⋃ n, A n) : ∃ n, F ⊆ A n := by
  induction F, hF using Set.Finite.induction_on with
  | empty => exact ⟨0, empty_subset _⟩
  | @insert a s _ _ ih =>
    obtain ⟨n₁, hn₁⟩ := mem_iUnion.mp (hsub (mem_insert a s))
    obtain ⟨n₂, hn₂⟩ := ih ((subset_insert a s).trans hsub)
    exact ⟨max n₁ n₂, insert_subset (hmono (le_max_left n₁ n₂) hn₁)
      (hn₂.trans (hmono (le_max_right n₁ n₂)))⟩

private lemma reflTransGen_to_end_of_chain {len : ℕ} {z : Fin (2 * len + 1) → α}
    (hz : IsMixedAugmentingChain M N E₀ E₁ I z) (k : Fin (2 * len + 1)) :
    Relation.ReflTransGen (mixedExchangeArc M N E₀ E₁ I) (z k) (z ⟨2 * len, by omega⟩) := by
  suffices h : ∀ t : ℕ, (ht : t ≤ 2 * len) → (k : ℕ) ≤ t →
      Relation.ReflTransGen (mixedExchangeArc M N E₀ E₁ I) (z k) (z ⟨t, by omega⟩) from
    h (2 * len) le_rfl (Nat.le_of_lt_succ k.2)
  intro t
  induction t with
  | zero =>
    intro _ hk0
    have hkeq : k = ⟨0, by omega⟩ := Fin.ext (Nat.eq_zero_of_le_zero hk0)
    rw [hkeq]
  | succ t ih =>
    intro ht hkt
    rcases eq_or_lt_of_le hkt with hkeq | hklt
    · rw [show (⟨t + 1, by omega⟩ : Fin (2 * len + 1)) = k from Fin.ext hkeq.symm]
    · exact (ih (by omega) (by omega)).tail (hz.step ⟨t, by omega⟩)

end MixedReachability

/-! ### 2. Reachability Invariant and Cone Stabilization -/

section Stabilization

variable {α : Type*} {M N : Matroid α} {E₀ E₁ I K : Set α} {x : α}

/-- Reachability invariant: every element reachable from `x ∈ E₀` via `mixedExchangeArc` that lies
outside `M.closure I` belongs to `E₀`. -/
theorem mixedExchangeReachable_sdiff_closure_subset_left
    (hIN : N.Indep I) (hIE : I ⊆ M.E) (hsep : N.IsSeparator E₀) (hx : x ∈ E₀) :
    mixedExchangeReachable M N E₀ E₁ I x \ M.closure I ⊆ E₀ := by
  intro y ⟨hyR, hycl⟩
  have hwalk : ∀ z, Relation.ReflTransGen (mixedExchangeArc M N E₀ E₁ I) x z →
      z ∈ E₀ ∪ M.closure I := fun z hxz ↦ by
    induction hxz with
    | refl => exact Or.inl hx
    | @tail b c _ hbc _ =>
      rw [mixedExchangeArc_def] at hbc
      rcases hbc with ⟨-, -, hc⟩ | ⟨hb, hc, hccl, hbC⟩ | ⟨-, -, hc⟩
      · exact Or.inr (M.mem_closure_of_mem'
          ((M.fundCircuit_subset_insert b I hc.1).resolve_left hc.2)
          (hIE ((M.fundCircuit_subset_insert b I hc.1).resolve_left hc.2)))
      · have hC := hIN.fundCircuit_isCircuit hccl hc.2
        exact Or.inl (isCircuit_subset_of_mem_separator hsep hC hbC hb.2 (N.mem_fundCircuit c I))
      · have hpc := (N✶.fundCircuit_subset_insert b (properClosure M I ∩ E₁) hc.1).resolve_left
          hc.2
        exact Or.inr (mem_properClosure_iff.mp hpc.1).1
  exact (hwalk y hyR.2).resolve_right hycl

/-- If `x ∈ E₀ \ N.closure I` initiates no mixed augmenting chain for `I`, then every element
reachable from `x` in `mixedExchangeArc` lies in `M.closure I`. -/
theorem mixedExchangeReachable_subset_closure
    (hE : M.E = N.E) (hE₀ : E₀ ⊆ M.E) (hIN : N.Indep I) (hsep : N.IsSeparator E₀)
    (hx : x ∈ E₀ \ N.closure I)
    (hno_start : ¬ ∃ (len : ℕ) (q : Fin (2 * len + 1) → α),
      IsMixedAugmentingChain M N E₀ E₁ I q ∧ q 0 = x) :
    mixedExchangeReachable M N E₀ E₁ I x ⊆ M.closure I := by
  intro y hyR
  by_contra hycl
  have hyE₀ := mixedExchangeReachable_sdiff_closure_subset_left hIN
    (hIN.subset_ground.trans_eq hE.symm) hsep hx.1 ⟨hyR, hycl⟩
  obtain ⟨len, q, hq, hq0, -⟩ :=
    exists_isMixedAugmentingChain_of_reflTransGen hE hE₀ hx ⟨hyE₀, hycl⟩ hyR.2
  exact hno_start ⟨len, q, hq, hq0⟩

/-- **Proposition**: if `x ∈ E₀ \ N.closure I` initiates no mixed
augmenting chain for `I`, then every mixed augmenting chain `z` for `I` is disjoint from
`mixedExchangeReachable M N E₀ E₁ I x`. -/
theorem disjoint_range_mixedExchangeReachable
    (hE : M.E = N.E) (hE₀ : E₀ ⊆ M.E) (hx : x ∈ E₀ \ N.closure I)
    (hno_start : ¬ ∃ (len : ℕ) (q : Fin (2 * len + 1) → α),
      IsMixedAugmentingChain M N E₀ E₁ I q ∧ q 0 = x)
    {len : ℕ} {z : Fin (2 * len + 1) → α} (hz : IsMixedAugmentingChain M N E₀ E₁ I z) :
    Disjoint (range z) (mixedExchangeReachable M N E₀ E₁ I x) := by
  rw [disjoint_left]
  rintro _ ⟨k, rfl⟩ hwR
  have hreach := hwR.2.trans (reflTransGen_to_end_of_chain hz k)
  obtain ⟨m, q, hq, hq0, -⟩ :=
    exists_isMixedAugmentingChain_of_reflTransGen hE hE₀ hx hz.end_mem hreach
  exact hno_start ⟨m, q, hq, hq0⟩

/-- If `x ∈ E₀ \ N.closure I` initiates no mixed augmenting chain for `I`, `z` is a mixed
augmenting chain for `I`, and `K` is an `M`-independent superset of `symmDiff I (range z)`, then
`symmDiff I (range z)` and `K` have the same intersection with `E(x, I)` as `I`. -/
theorem mixedExchangeReachable_inter_eq_of_superset
    (hE : M.E = N.E) (hE₀ : E₀ ⊆ M.E) (hIM : M.Indep I) (hIN : N.Indep I)
    (hsep : N.IsSeparator E₀) (hKM : M.Indep K)
    {len : ℕ} {z : Fin (2 * len + 1) → α} (hz : IsMixedAugmentingChain M N E₀ E₁ I z)
    (hPK : symmDiff I (range z) ⊆ K) (hx : x ∈ E₀ \ N.closure I)
    (hno_start : ¬ ∃ (m : ℕ) (q : Fin (2 * m + 1) → α),
      IsMixedAugmentingChain M N E₀ E₁ I q ∧ q 0 = x) :
    let R := mixedExchangeReachable M N E₀ E₁ I x
    symmDiff I (range z) ∩ R = I ∩ R ∧ K ∩ R = I ∩ R := by
  intro R
  have hdj_P := disjoint_range_mixedExchangeReachable hE hE₀ hx hno_start hz
  have hR_cl := mixedExchangeReachable_subset_closure hE hE₀ hIN hsep hx hno_start
  have hJR : symmDiff I (range z) ∩ R = I ∩ R := by
    ext u
    simp only [mem_inter_iff, Set.mem_symmDiff]
    exact ⟨fun ⟨huJ, huR⟩ ↦ ⟨huJ.elim And.left
        (fun h ↦ False.elim (hdj_P.notMem_of_mem_right huR h.1)), huR⟩,
      fun ⟨huI, huR⟩ ↦ ⟨Or.inl ⟨huI, hdj_P.notMem_of_mem_right huR⟩, huR⟩⟩
  refine ⟨hJR, Subset.antisymm (fun u ⟨huK, huR⟩ ↦ ⟨?_, huR⟩)
    (hJR ▸ inter_subset_inter_left R hPK)⟩
  by_contra huI
  have hucl : u ∈ M.closure I := hR_cl huR
  have hC := hIM.fundCircuit_isCircuit hucl huI
  have hC_sub : M.fundCircuit u I ⊆ K := fun v hvC ↦ by
    rcases eq_or_ne v u with rfl | hvu
    · exact huK
    · have hvI := (M.fundCircuit_subset_insert u I hvC).resolve_left hvu
      have harc : mixedExchangeArc M N E₀ E₁ I u v :=
        (mixedExchangeArc_iff_of_notMem huI).mpr ⟨⟨huR.1, huI⟩, hucl, hvC, hvu⟩
      have hvR := mem_mixedExchangeReachable_of_arc hE hIM.subset_ground huR harc
      exact hPK ((hJR.symm.subset ⟨hvI, hvR⟩).1)
  exact hC.not_indep (hKM.subset hC_sub)

/-- **Corollary** in abstract form: whenever `K ∩ R = I ∩ R` and
`R ⊆ M.closure I`, every `y ∈ R \ I` stays in `M.closure K` with `M.fundCircuit y K =
M.fundCircuit y I ⊆ R`. -/
theorem mixedExchangeReachable_fundCircuit_eq_of_inter_eq
    (hE : M.E = N.E) (hIM : M.Indep I) (hKM : M.Indep K)
    (hKR : K ∩ mixedExchangeReachable M N E₀ E₁ I x =
      I ∩ mixedExchangeReachable M N E₀ E₁ I x)
    (hR_cl : mixedExchangeReachable M N E₀ E₁ I x ⊆ M.closure I)
    {y : α} (hy : y ∈ mixedExchangeReachable M N E₀ E₁ I x \ I) :
    y ∈ M.closure K ∧ M.fundCircuit y K = M.fundCircuit y I ∧
      M.fundCircuit y I ⊆ mixedExchangeReachable M N E₀ E₁ I x := by
  have hycl := hR_cl hy.1
  have hC_sub_R : M.fundCircuit y I ⊆ mixedExchangeReachable M N E₀ E₁ I x := fun v hvC ↦ by
    rcases eq_or_ne v y with rfl | hvy
    · exact hy.1
    · have harc : mixedExchangeArc M N E₀ E₁ I y v :=
        (mixedExchangeArc_iff_of_notMem hy.2).mpr ⟨⟨hy.1.1, hy.2⟩, hycl, hvC, hvy⟩
      exact mem_mixedExchangeReachable_of_arc hE hIM.subset_ground hy.1 harc
  have hsdiff_K : M.fundCircuit y I \ {y} ⊆ K := fun v ⟨hvC, hvy⟩ ↦
    (hKR.symm.subset ⟨(M.fundCircuit_subset_insert y I hvC).resolve_left hvy, hC_sub_R hvC⟩).1
  obtain ⟨hyclK, hCeq⟩ := mem_closure_and_fundCircuit_eq_of_sdiff_subset hIM hKM hycl hy.2 hsdiff_K
  exact ⟨hyclK, hCeq, hC_sub_R⟩

/-- **Corollary** in abstract form: for `y ∈ R ∩ I ∩ E₁`, `y`
has the same `N✶`-fundamental cocircuit with respect to `properClosure M K ∩ E₁` and
`properClosure M I ∩ E₁`, and the same outgoing `mixedExchangeArc`s in `D(I)` and `D(K)`. -/
theorem mixedExchangeReachable_dual_fundCircuit_eq_of_inter_eq
    (hE : M.E = N.E) (hdj : Disjoint E₀ E₁) (hun : E₀ ∪ E₁ = M.E) (hsep : N.IsSeparator E₀)
    (hIM : M.Indep I) (hKM : M.Indep K)
    (hYI : N✶.Indep (properClosure M I ∩ E₁)) (hYK : N✶.Indep (properClosure M K ∩ E₁))
    (hsafe : IsDuallySafe M N E₁ I)
    (hKR : K ∩ mixedExchangeReachable M N E₀ E₁ I x =
      I ∩ mixedExchangeReachable M N E₀ E₁ I x)
    (hR_cl : mixedExchangeReachable M N E₀ E₁ I x ⊆ M.closure I)
    {y : α} (hy : y ∈ mixedExchangeReachable M N E₀ E₁ I x ∩ I ∩ E₁) :
    y ∈ N✶.closure (properClosure M K ∩ E₁) ∧
      N✶.fundCircuit y (properClosure M K ∩ E₁) =
        N✶.fundCircuit y (properClosure M I ∩ E₁) ∧
      (∀ w, mixedExchangeArc M N E₀ E₁ I y w ↔ mixedExchangeArc M N E₀ E₁ K y w) := by
  have hycl := hsafe.subset_dual_closure_inter hdj (hun.trans hE) hsep ⟨hy.1.2, hy.2⟩
  have hy_not : y ∉ properClosure M I ∩ E₁ := fun h ↦ (mem_properClosure_iff.mp h.1).2 hy.1.2
  have hsub : N✶.fundCircuit y (properClosure M I ∩ E₁) \ {y} ⊆ properClosure M K ∩ E₁ := by
    intro w ⟨hwC, hwy⟩
    have hwYI := (N✶.fundCircuit_subset_insert y (properClosure M I ∩ E₁) hwC).resolve_left hwy
    have harc : mixedExchangeArc M N E₀ E₁ I y w :=
      (mixedExchangeArc_iff_of_mem_right hdj hy.1.2 hy.2).mpr ⟨hycl, hwC, hwy⟩
    have hwR := mem_mixedExchangeReachable_of_arc hE hIM.subset_ground hy.1.1 harc
    have hw_notI : w ∉ I := (mem_properClosure_iff.mp hwYI.1).2
    have hw_notK : w ∉ K := fun hwK ↦ hw_notI (hKR.subset ⟨hwK, hwR⟩).1
    have hwclK := (mixedExchangeReachable_fundCircuit_eq_of_inter_eq hE hIM hKM hKR hR_cl
      ⟨hwR, hw_notI⟩).1
    exact ⟨mem_properClosure_iff.mpr ⟨hwclK, hw_notK⟩, hwYI.2⟩
  obtain ⟨hyclK, hCeq⟩ :=
    mem_closure_and_fundCircuit_eq_of_sdiff_subset hYI hYK hycl hy_not hsub
  have hyK : y ∈ K := (hKR.symm.subset ⟨hy.1.2, hy.1.1⟩).1
  refine ⟨hyclK, hCeq, fun w ↦ ?_⟩
  rw [mixedExchangeArc_iff_of_mem_right hdj hy.1.2 hy.2,
    mixedExchangeArc_iff_of_mem_right hdj hyK hy.2, hCeq]
  exact ⟨fun ⟨_, hw⟩ ↦ ⟨hyclK, hw⟩, fun ⟨_, hw⟩ ↦ ⟨hycl, hw⟩⟩

/-- **One-step cone stabilization**: augmenting a nice dually safe feasible set `I` along a chain
`z` and extending to a nice feasible set `K ⊇ symmDiff I (range z)` stabilizes `E(x, I)`,
`I ∩ E(x, I)`, `M`-fundamental circuits, `N✶`-fundamental cocircuits, and outgoing
`mixedExchangeArc`s whenever `x ∈ E₀ \ N.closure I` initiates no chain for `I`. -/
theorem mixedExchangeReachable_stabilize_step
    (hE : M.E = N.E) (hdj : Disjoint E₀ E₁) (hun : E₀ ∪ E₁ = M.E) (hsep : N.IsSeparator E₀)
    (hI : M.IsNiceFeasible N I) (hsafe : IsDuallySafe M N E₁ I)
    {len : ℕ} {z : Fin (2 * len + 1) → α} (hz : IsMixedAugmentingChain M N E₀ E₁ I z)
    (hK : M.IsNiceFeasible N K) (hPK : symmDiff I (range z) ⊆ K)
    (hx : x ∈ E₀ \ N.closure I)
    (hno_start : ¬ ∃ (m : ℕ) (q : Fin (2 * m + 1) → α),
      IsMixedAugmentingChain M N E₀ E₁ I q ∧ q 0 = x) :
    let R := mixedExchangeReachable M N E₀ E₁ I x
    K ∩ R = I ∩ R ∧
      (∀ y ∈ R \ I, y ∈ M.closure K ∧ M.fundCircuit y K = M.fundCircuit y I ∧
        M.fundCircuit y I ⊆ R) ∧
      (∀ y ∈ R ∩ I ∩ E₁, y ∈ N✶.closure (properClosure M K ∩ E₁) ∧
        N✶.fundCircuit y (properClosure M K ∩ E₁) =
          N✶.fundCircuit y (properClosure M I ∩ E₁)) ∧
      (∀ u v, u ∈ R → mixedExchangeArc M N E₀ E₁ I u v → mixedExchangeArc M N E₀ E₁ K u v) ∧
      R ⊆ mixedExchangeReachable M N E₀ E₁ K x := by
  intro R
  have hE₀ : E₀ ⊆ M.E := hun ▸ subset_union_left
  have hdj_P := disjoint_range_mixedExchangeReachable hE hE₀ hx hno_start hz
  have hR_cl := mixedExchangeReachable_subset_closure hE hE₀ hI.indep_right hsep hx hno_start
  obtain ⟨hJR, hKR⟩ := mixedExchangeReachable_inter_eq_of_superset hE hE₀ hI.indep_left
    hI.indep_right hsep hK.indep_left hz hPK hx hno_start
  have hYI : N✶.Indep (properClosure M I ∩ E₁) :=
    (coindep_def.mp (coindep_properClosure_of_isFeasible hI.isFeasible)).subset inter_subset_left
  have hYK : N✶.Indep (properClosure M K ∩ E₁) :=
    (coindep_def.mp (coindep_properClosure_of_isFeasible hK.isFeasible)).subset inter_subset_left
  have harc : ∀ u v, u ∈ R →
      mixedExchangeArc M N E₀ E₁ I u v → mixedExchangeArc M N E₀ E₁ K u v := by
    intro u v huR huv
    have hvR := mem_mixedExchangeReachable_of_arc hE hI.subset_ground_left huR huv
    have hout_notP : ∀ w, mixedExchangeArc M N E₀ E₁ I u w → w ∉ range z := fun w huw ↦
      hdj_P.notMem_of_mem_right (mem_mixedExchangeReachable_of_arc hE hI.subset_ground_left huR huw)
    have huv_J := mixedExchangeArc_symmDiff_of_disjoint hE hdj hun hsep hI hsafe hz
      (hdj_P.notMem_of_mem_right huR) hout_notP huv
    have hu_iff : u ∈ K ↔ u ∈ symmDiff I (range z) :=
      ⟨fun h ↦ (hJR.symm.subset (hKR.subset ⟨h, huR⟩)).1,
       fun h ↦ hPK h⟩
    have hv_iff : v ∈ K ↔ v ∈ symmDiff I (range z) :=
      ⟨fun h ↦ (hJR.symm.subset (hKR.subset ⟨h, hvR⟩)).1,
       fun h ↦ hPK h⟩
    exact mixedExchangeArc_of_subset hK.indep_left hK.indep_right hYK hPK hu_iff hv_iff huv_J
  have hsub_R : R ⊆ mixedExchangeReachable M N E₀ E₁ K x := by
    rintro y ⟨hyE, hxy⟩
    have hwalk : ∀ w, Relation.ReflTransGen (mixedExchangeArc M N E₀ E₁ I) x w →
        w ∈ R ∧ Relation.ReflTransGen (mixedExchangeArc M N E₀ E₁ K) x w := fun w hxw ↦ by
      induction hxw with
      | refl => exact ⟨mem_mixedExchangeReachable_self (hE₀ hx.1), .refl⟩
      | @tail b c _ hbc ih =>
        exact ⟨mem_mixedExchangeReachable_of_arc hE hI.subset_ground_left ih.1 hbc,
          ih.2.tail (harc b c ih.1 hbc)⟩
    exact ⟨hyE, (hwalk y hxy).2⟩
  refine ⟨hKR, fun y hy ↦ mixedExchangeReachable_fundCircuit_eq_of_inter_eq hE hI.indep_left
      hK.indep_left hKR hR_cl hy,
    fun y hy ↦ ?_, harc, hsub_R⟩
  have hdual := mixedExchangeReachable_dual_fundCircuit_eq_of_inter_eq hE hdj hun hsep
    hI.indep_left hK.indep_left hYI hYK hsafe hKR hR_cl hy
  exact ⟨hdual.1, hdual.2.1⟩

/-- **Lemma 6.1**: along a sequence `I : ℕ → Set α` of nice
dually safe feasible sets where each step `n ≥ n₀` either keeps `I (n + 1) = I n` or extends
`symmDiff (I n) (range z_n)`, if `x ∈ E₀ \ N.closure (I n)` initiates no mixed augmenting chain
for any `n ≥ n₀`, then for all `ℓ ≥ m ≥ n₀`:
1. `I ℓ ∩ E(x, m) = I m ∩ E(x, m)`;
2. for `y ∈ E(x, m) \ I m`, `y ∈ M.closure (I ℓ)` and
   `M.fundCircuit y (I ℓ) = M.fundCircuit y (I m) ⊆ E(x, m)`;
3. for `y ∈ E(x, m) ∩ I m ∩ E₁`, `y ∈ N✶.closure (properClosure M (I ℓ) ∩ E₁)` and
   `N✶.fundCircuit y (properClosure M (I ℓ) ∩ E₁) = N✶.fundCircuit y (properClosure M (I m) ∩ E₁)`;
4. outgoing `mixedExchangeArc`s from `E(x, m)` at step `m` persist at step `ℓ`;
5. `E(x, m) ⊆ E(x, ℓ)`. -/
theorem mixedExchangeReachable_stabilize_of_le {I : ℕ → Set α} {n₀ m ℓ : ℕ}
    (hE : M.E = N.E) (hdj : Disjoint E₀ E₁) (hun : E₀ ∪ E₁ = M.E) (hsep : N.IsSeparator E₀)
    (hI : ∀ n, M.IsNiceFeasible N (I n)) (hsafe : ∀ n, IsDuallySafe M N E₁ (I n))
    (hstep : ∀ n, n₀ ≤ n → I (n + 1) = I n ∨
      ∃ (len : ℕ) (z : Fin (2 * len + 1) → α),
        IsMixedAugmentingChain M N E₀ E₁ (I n) z ∧ symmDiff (I n) (range z) ⊆ I (n + 1))
    (hx : ∀ n, n₀ ≤ n → x ∈ E₀ \ N.closure (I n))
    (hno_start : ∀ n, n₀ ≤ n → ¬ ∃ (len : ℕ) (q : Fin (2 * len + 1) → α),
      IsMixedAugmentingChain M N E₀ E₁ (I n) q ∧ q 0 = x)
    (hm : n₀ ≤ m) (hmℓ : m ≤ ℓ) :
    let R_m := mixedExchangeReachable M N E₀ E₁ (I m) x
    I ℓ ∩ R_m = I m ∩ R_m ∧
      (∀ y ∈ R_m \ I m, y ∈ M.closure (I ℓ) ∧
        M.fundCircuit y (I ℓ) = M.fundCircuit y (I m) ∧ M.fundCircuit y (I m) ⊆ R_m) ∧
      (∀ y ∈ R_m ∩ I m ∩ E₁, y ∈ N✶.closure (properClosure M (I ℓ) ∩ E₁) ∧
        N✶.fundCircuit y (properClosure M (I ℓ) ∩ E₁) =
          N✶.fundCircuit y (properClosure M (I m) ∩ E₁)) ∧
      (∀ u v, u ∈ R_m →
        mixedExchangeArc M N E₀ E₁ (I m) u v → mixedExchangeArc M N E₀ E₁ (I ℓ) u v) ∧
      R_m ⊆ mixedExchangeReachable M N E₀ E₁ (I ℓ) x := by
  intro R_m
  have hE₀ : E₀ ⊆ M.E := hun ▸ subset_union_left
  have hcore : I ℓ ∩ R_m = I m ∩ R_m ∧
      (∀ u v, u ∈ R_m →
        mixedExchangeArc M N E₀ E₁ (I m) u v → mixedExchangeArc M N E₀ E₁ (I ℓ) u v) ∧
      R_m ⊆ mixedExchangeReachable M N E₀ E₁ (I ℓ) x := by
    induction ℓ, hmℓ using Nat.le_induction with
    | base => exact ⟨rfl, fun _ _ _ h ↦ h, Subset.rfl⟩
    | succ k hmk ih =>
      obtain ⟨hIk, harc_k, hsub_k⟩ := ih
      have hk : n₀ ≤ k := hm.trans hmk
      rcases hstep k hk with hEq | ⟨len, z, hz, hPK⟩
      · refine ⟨hEq ▸ hIk, fun u v hu huv ↦ hEq ▸ harc_k u v hu huv, hEq ▸ hsub_k⟩
      · obtain ⟨hIk1, -, -, harc_step, hsub_step⟩ :=
          mixedExchangeReachable_stabilize_step hE hdj hun hsep (hI k) (hsafe k) hz
            (hI (k + 1)) hPK (hx k hk) (hno_start k hk)
        refine ⟨?_, fun u v hu huv ↦ harc_step u v (hsub_k hu) (harc_k u v hu huv),
          hsub_k.trans hsub_step⟩
        rw [← inter_eq_self_of_subset_right hsub_k, ← inter_assoc, hIk1, inter_assoc,
          inter_eq_self_of_subset_right hsub_k, hIk]
  obtain ⟨hIℓ, harc_ℓ, hsub_ℓ⟩ := hcore
  have hR_cl := mixedExchangeReachable_subset_closure hE hE₀ (hI m).indep_right hsep
    (hx m hm) (hno_start m hm)
  have hYm : N✶.Indep (properClosure M (I m) ∩ E₁) :=
    (coindep_def.mp (coindep_properClosure_of_isFeasible (hI m).isFeasible)).subset
      inter_subset_left
  have hYℓ : N✶.Indep (properClosure M (I ℓ) ∩ E₁) :=
    (coindep_def.mp (coindep_properClosure_of_isFeasible (hI ℓ).isFeasible)).subset
      inter_subset_left
  refine ⟨hIℓ,
    fun y hy ↦ mixedExchangeReachable_fundCircuit_eq_of_inter_eq hE (hI m).indep_left
      (hI ℓ).indep_left hIℓ hR_cl hy,
    fun y hy ↦ ?_, harc_ℓ, hsub_ℓ⟩
  have hdual := mixedExchangeReachable_dual_fundCircuit_eq_of_inter_eq hE hdj hun hsep
    (hI m).indep_left (hI ℓ).indep_left hYm hYℓ (hsafe m) hIℓ hR_cl hy
  exact ⟨hdual.1, hdual.2.1⟩

end Stabilization

/-! ### 3. Minimal Augmenting Sequence and Proof of the Key Lemma -/

section KeyLemmaProof

variable {α : Type*} {M N : Matroid α} {E₀ E₁ : Set α} {e : α}

private lemma exists_minimal_augmenting_seq
    (hdj : Disjoint E₀ E₁) (hun : E₀ ∪ E₁ = M.E) (hsep : N.IsSeparator E₀)
    (hcond : M.HasStrongWaveCondition N) (φ : α → ℕ) :
    ∃ I : ℕ → Set α,
      I 0 = ∅ ∧
      (∀ n, M.IsNiceFeasible N (I n)) ∧
      (∀ n, IsDuallySafe M N E₁ (I n)) ∧
      (∀ n, (∃ (len : ℕ) (x : Fin (2 * len + 1) → α),
          IsMixedAugmentingChain M N E₀ E₁ (I n) x ∧
          (∀ (len' : ℕ) (q : Fin (2 * len' + 1) → α),
            IsMixedAugmentingChain M N E₀ E₁ (I n) q → φ (x 0) ≤ φ (q 0)) ∧
          symmDiff (I n) (range x) ⊆ I (n + 1) ∧
          N.closure (insert (x 0) (I n)) ∩ E₀ ⊆ N.closure (I (n + 1)) ∩ E₀) ∨
        (I (n + 1) = I n ∧ ¬ ∃ P, IsMixedAugmentingPath M N E₀ E₁ (I n) P)) ∧
      Monotone (fun n ↦ N.closure (I n) ∩ E₀) := by
  classical
  have hE : M.E = N.E := hcond.ground_eq
  let hasChain : Set α → Prop := fun S ↦ ∃ (m len : ℕ) (x : Fin (2 * len + 1) → α),
    IsMixedAugmentingChain M N E₀ E₁ S x ∧ φ (x 0) = m
  have hpath_iff_chain : ∀ S, (∃ P, IsMixedAugmentingPath M N E₀ E₁ S P) ↔ hasChain S := by
    intro S
    refine ⟨fun ⟨P, hP⟩ ↦ ?_, fun ⟨_, len, x, hx, _⟩ ↦
      ⟨range x, (isMixedAugmentingPath_def M N E₀ E₁ S (range x)).mpr ⟨len, x, hx, rfl⟩⟩⟩
    obtain ⟨len, x, hx, -⟩ := (isMixedAugmentingPath_def M N E₀ E₁ S P).mp hP
    exact ⟨φ (x 0), len, x, hx, rfl⟩
  let State := {S : Set α // M.IsNiceFeasible N S ∧ IsDuallySafe M N E₁ S}
  let nextStep : State → State := fun s ↦
    if hex : hasChain s.1 then
      let x := (Nat.find_spec hex).choose_spec.choose
      let hx := (Nat.find_spec hex).choose_spec.choose_spec.1
      let hK := hx.exists_superset_symmDiff_isNiceFeasible_duallySafe
        hE hdj hun hsep s.2.1 s.2.2
      ⟨symmDiff s.1 (range x) ∪ hK.choose, hK.choose_spec.2.1, hK.choose_spec.2.2.1⟩
    else s
  let seq : ℕ → State :=
    Nat.rec ⟨∅, IsNiceFeasible.empty hcond, isDuallySafe_empty M N E₁⟩ fun _ s ↦ nextStep s
  have hstep_all : ∀ n,
      ((∃ (len : ℕ) (x : Fin (2 * len + 1) → α),
          IsMixedAugmentingChain M N E₀ E₁ (seq n).1 x ∧
          (∀ (len' : ℕ) (q : Fin (2 * len' + 1) → α),
            IsMixedAugmentingChain M N E₀ E₁ (seq n).1 q → φ (x 0) ≤ φ (q 0)) ∧
          symmDiff (seq n).1 (range x) ⊆ (seq (n + 1)).1 ∧
          N.closure (insert (x 0) (seq n).1) ∩ E₀ ⊆ N.closure (seq (n + 1)).1 ∩ E₀) ∨
        ((seq (n + 1)).1 = (seq n).1 ∧ ¬ ∃ P, IsMixedAugmentingPath M N E₀ E₁ (seq n).1 P)) ∧
      N.closure (seq n).1 ∩ E₀ ⊆ N.closure (seq (n + 1)).1 ∩ E₀ := by
    intro n
    by_cases hex : hasChain (seq n).1
    · let x := (Nat.find_spec hex).choose_spec.choose
      let hx := (Nat.find_spec hex).choose_spec.choose_spec.1
      let hK := hx.exists_superset_symmDiff_isNiceFeasible_duallySafe
        hE hdj hun hsep (seq n).2.1 (seq n).2.2
      have hseq_succ : (seq (n + 1)).1 = symmDiff (seq n).1 (range x) ∪ hK.choose := by
        change (nextStep (seq n)).1 = _
        dsimp only [nextStep]
        rw [dite_eq_left hex]
      have hmin : ∀ (len' : ℕ) (q : Fin (2 * len' + 1) → α),
          IsMixedAugmentingChain M N E₀ E₁ (seq n).1 q → φ (x 0) ≤ φ (q 0) := by
        intro len' q hq
        rw [(Nat.find_spec hex).choose_spec.choose_spec.2]
        exact Nat.find_min' hex ⟨len', q, hq, rfl⟩
      have hsub_sym : symmDiff (seq n).1 (range x) ⊆ (seq (n + 1)).1 := by
        rw [hseq_succ]; exact subset_union_left
      have hcl_eq := (hx.duallySafe_and_indep_and_closures hE hdj hun hsep
        (seq n).2.1.isFeasible (seq n).2.2).2.2.2.2.1
      have hcl_next : N.closure (insert (x 0) (seq n).1) ∩ E₀ ⊆
          N.closure (seq (n + 1)).1 ∩ E₀ := by
        rw [← hcl_eq]
        exact inter_subset_inter_left E₀ (N.closure_subset_closure hsub_sym)
      refine ⟨Or.inl ⟨_, x, hx, hmin, hsub_sym, hcl_next⟩, ?_⟩
      exact (inter_subset_inter_left E₀ (N.closure_subset_closure (subset_insert _ _))).trans
        hcl_next
    · have hseq_succ : (seq (n + 1)).1 = (seq n).1 := by
        change (nextStep (seq n)).1 = _
        dsimp only [nextStep]
        rw [dite_eq_right hex]
      refine ⟨Or.inr ⟨hseq_succ, (hpath_iff_chain _).not.mpr hex⟩, hseq_succ ▸ Subset.rfl⟩
  exact ⟨fun n ↦ (seq n).1, rfl, fun n ↦ (seq n).2.1, fun n ↦ (seq n).2.2,
    fun n ↦ (hstep_all n).1, monotone_nat_of_le_succ fun n ↦ (hstep_all n).2⟩

/-- **Key Lemma**: if `M` is finitary, `N ↾ E₀` is finitary across a
separator partition `E₀ ⊔ E₁ = M.E` with `E₀` countable, and `M.HasStrongWaveCondition N` holds,
then for every `e ∈ E₀` there exists a nice dually safe feasible set `I` with `e ∈ N.closure I`. -/
theorem exists_isNiceFeasible_duallySafe_mem_closure_of_hasStrongWaveCondition
    [M.Finitary] [(N ↾ E₀).Finitary]
    (hdj : Disjoint E₀ E₁) (hun : E₀ ∪ E₁ = M.E) (hsep : N.IsSeparator E₀)
    (hcnt : E₀.Countable) (hcond : M.HasStrongWaveCondition N) (he : e ∈ E₀) :
    ∃ I, M.IsNiceFeasible N I ∧ IsDuallySafe M N E₁ I ∧ e ∈ N.closure I := by
  classical
  have hE : M.E = N.E := hcond.ground_eq
  have hE₀ : E₀ ⊆ M.E := hun ▸ subset_union_left
  have hE₀_N : E₀ ⊆ N.E := hE₀.trans_eq hE
  obtain ⟨φ, hφ⟩ := countable_iff_exists_injOn.mp hcnt
  obtain ⟨I, -, hI, hsafe, hstep, hmono⟩ :=
    exists_minimal_augmenting_seq hdj hun hsep hcond φ
  have hfin_lt : ∀ k : ℕ, {y ∈ E₀ | φ y < k}.Finite := fun k ↦
    Finite.of_injective (fun y : {y // y ∈ E₀ ∧ φ y < k} ↦ (⟨φ y.1, y.2.2⟩ : Fin k))
      fun a b hab ↦ Subtype.ext (hφ a.2.1 b.2.1 (congrArg Fin.val hab))
  set U := ⋃ n, N.closure (I n)
  set X := E₀ \ U
  suffices hX_emp : X = ∅ by
    have heU : e ∈ U := by_contra fun heU ↦ eq_empty_iff_forall_notMem.mp hX_emp e ⟨he, heU⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp heU
    exact ⟨I n, hI n, hsafe n, hn⟩
  by_contra hX_ne_emp
  have hX_ne : X.Nonempty := nonempty_iff_ne_empty.mpr hX_ne_emp
  have hnx_ex : ∀ x : ↑X, ∃ n, {y ∈ E₀ \ X | φ y < φ x.1} ⊆ N.closure (I n) ∩ E₀ := fun x ↦
    exists_subset_of_finite_subset_iUnion_monotone
      ((hfin_lt (φ x.1)).subset fun y hy ↦ ⟨hy.1.1, hy.2⟩) hmono
      fun y hy ↦ by
        obtain ⟨n, hn⟩ := mem_iUnion.mp (by_contra fun hyU ↦ hy.1.2 ⟨hy.1.1, hyU⟩ : y ∈ U)
        exact mem_iUnion.mpr ⟨n, hn, hy.1.1⟩
  choose nx hnx using hnx_ex
  have hx_not_cl : ∀ (x : ↑X) (n : ℕ), x.1 ∈ E₀ \ N.closure (I n) :=
    fun x n ↦ ⟨x.2.1, fun hcl ↦ x.2.2 (mem_iUnion.mpr ⟨n, hcl⟩)⟩
  have hno_start : ∀ (x : ↑X) (n : ℕ), nx x ≤ n →
      ¬ ∃ (len : ℕ) (q : Fin (2 * len + 1) → α),
        IsMixedAugmentingChain M N E₀ E₁ (I n) q ∧ q 0 = x.1 := by
    rintro x n hle ⟨len, q, hq, hq0⟩
    rcases hstep n with ⟨len_n, x_n, hx_n, hmin, -, hcl_next⟩ | ⟨_, hno_path⟩
    · set s := x_n 0
      have hs_mem : s ∈ E₀ \ N.closure (I n) := hx_n.start_mem
      have hs_cl1 : s ∈ N.closure (I (n + 1)) :=
        (hcl_next ⟨N.mem_closure_of_mem' (mem_insert _ _) (hE ▸ hE₀ hs_mem.1), hs_mem.1⟩).1
      have hs_notX : s ∉ X := fun hsX ↦ hsX.2 (mem_iUnion.mpr ⟨n + 1, hs_cl1⟩)
      have hs_ne : φ s ≠ φ x.1 := fun heq ↦ hs_notX (hφ hs_mem.1 x.2.1 heq ▸ x.2)
      exact hs_mem.2 (hmono hle (hnx x ⟨⟨hs_mem.1, hs_notX⟩,
        lt_of_le_of_ne (hq0 ▸ hmin len q hq) hs_ne⟩)).1
    · exact hno_path ⟨range q,
        (isMixedAugmentingPath_def M N E₀ E₁ (I n) (range q)).mpr ⟨len, q, hq, rfl⟩⟩
  have hstep' : ∀ n, I (n + 1) = I n ∨ ∃ (len : ℕ) (z : Fin (2 * len + 1) → α),
      IsMixedAugmentingChain M N E₀ E₁ (I n) z ∧ symmDiff (I n) (range z) ⊆ I (n + 1) :=
    fun n ↦ (hstep n).elim (fun ⟨len, z, hz, _, hsub, _⟩ ↦ Or.inr ⟨len, z, hz, hsub⟩)
      fun ⟨hEq, _⟩ ↦ Or.inl hEq
  have hstab : ∀ (x : ↑X) {m ℓ : ℕ}, nx x ≤ m → m ≤ ℓ →
      I ℓ ∩ mixedExchangeReachable M N E₀ E₁ (I m) x.1 =
        I m ∩ mixedExchangeReachable M N E₀ E₁ (I m) x.1 ∧
      (∀ y ∈ mixedExchangeReachable M N E₀ E₁ (I m) x.1 \ I m,
        y ∈ M.closure (I m) ∧
        M.fundCircuit y (I m) ⊆ mixedExchangeReachable M N E₀ E₁ (I m) x.1) ∧
      mixedExchangeReachable M N E₀ E₁ (I m) x.1 ⊆
        mixedExchangeReachable M N E₀ E₁ (I ℓ) x.1 := by
    intro x m ℓ hm hmℓ
    obtain ⟨h1, h2, -, -, h5⟩ := mixedExchangeReachable_stabilize_of_le hE hdj hun hsep hI hsafe
      (fun k _ ↦ hstep' k) (fun k _ ↦ hx_not_cl x k) (fun k hk ↦ hno_start x k hk) hm hmℓ
    exact ⟨h1, fun y hy ↦ ⟨mixedExchangeReachable_subset_closure hE hE₀ (hI m).indep_right
      hsep (hx_not_cl x m) (hno_start x m hm) hy.1, (h2 y hy).2.2⟩, h5⟩
  set W := ⋃ (x : ↑X) (n ≥ nx x), mixedExchangeReachable M N E₀ E₁ (I n) x.1
  set B := W ∩ {u : α | ∃ m₀, ∀ n ≥ m₀, u ∈ I n}
  have hWM : W ⊆ M.E := iUnion_subset fun x ↦ iUnion₂_subset fun n _ ↦
    mixedExchangeReachable_subset_ground M N E₀ E₁ (I n) x.1
  have hWN : W ⊆ N.E := hWM.trans_eq hE
  have hXW : X ⊆ W := fun x hxX ↦ mem_iUnion.mpr ⟨⟨x, hxX⟩,
    mem_iUnion₂.mpr ⟨nx ⟨x, hxX⟩, le_rfl, mem_mixedExchangeReachable_self (hE₀ hxX.1)⟩⟩
  have hB_fin_sub : ∀ {F : Set α}, F.Finite → F ⊆ B → ∃ m₀, ∀ n ≥ m₀, F ⊆ I n := by
    intro F hFfin hFB
    obtain ⟨m₀, hm₀⟩ := exists_subset_of_finite_subset_iUnion_monotone
      (A := fun m₀ : ℕ ↦ {u : α | ∀ n ≥ m₀, u ∈ I n}) hFfin
      (fun m₁ m₂ h12 u hu n hn ↦ hu n (h12.trans hn)) fun u hu ↦ mem_iUnion.mpr (hFB hu).2
    exact ⟨m₀, fun n hn u huF ↦ hm₀ huF n hn⟩
  have hBM : M.Indep B := indep_of_forall_finite_subset_indep B fun F hFB hFfin ↦
    let ⟨m₀, hm₀⟩ := hB_fin_sub hFfin hFB; (hI m₀).indep_left.subset (hm₀ m₀ le_rfl)
  have hB_cone_iff : ∀ (x : ↑X) {m : ℕ}, nx x ≤ m → ∀ {u : α},
      u ∈ mixedExchangeReachable M N E₀ E₁ (I m) x.1 → (u ∈ B ↔ u ∈ I m) := by
    intro x m hm u huR
    refine ⟨fun ⟨_, m₀, hm₀⟩ ↦ ((hstab x hm (le_max_left m m₀)).1.subset
        ⟨hm₀ (max m m₀) (le_max_right m m₀), huR⟩).1,
      fun huIm ↦ ⟨mem_iUnion.mpr ⟨x, mem_iUnion₂.mpr ⟨m, hm, huR⟩⟩, m, fun n hn ↦
        ((hstab x hm hn).1.symm.subset ⟨huIm, huR⟩).1⟩⟩
  have hW_clM : W ⊆ M.closure B := fun u huW ↦ (em (u ∈ B)).elim
    (fun huB ↦ M.mem_closure_of_mem' huB (hWM huW)) fun huB ↦ by
      obtain ⟨x, hx⟩ := mem_iUnion.mp huW
      obtain ⟨m, hm, huR⟩ := mem_iUnion₂.mp hx
      have huIm : u ∉ I m := fun huIm ↦ huB ((hB_cone_iff x hm huR).mpr huIm)
      obtain ⟨hucl_m, hC_sub⟩ := (hstab x hm le_rfl).2.1 u ⟨huR, huIm⟩
      have hC := (hI m).indep_left.fundCircuit_isCircuit hucl_m huIm
      have hCsdiff_B : M.fundCircuit u (I m) \ {u} ⊆ B := fun z ⟨hzC, hzu⟩ ↦
        (hB_cone_iff x hm (hC_sub hzC)).mpr
          ((M.fundCircuit_subset_insert u (I m) hzC).resolve_left hzu)
      exact M.closure_subset_closure hCsdiff_B
        (hC.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit u (I m)))
  have hB_baseM : (M ↾ W).IsBase B :=
    (isBase_restrict_iff hWM).mpr (hBM.isBasis_of_subset_of_subset_closure inter_subset_left hW_clM)
  have hB₁_indN : (N.contractTo W).Indep (B ∩ E₁) := by
    rw [contractTo_indep_iff_dual_restrict_spanning' hWN]
    refine ⟨inter_subset_left.trans inter_subset_left,
      (spanning_iff_ground_subset_closure
        (by rw [restrict_ground_eq]; exact sdiff_subset)).mpr ?_⟩
    rw [restrict_ground_eq,
      restrict_closure_eq N✶ sdiff_subset (by rw [dual_ground]; exact hWN)]
    refine subset_inter (fun y hyW ↦ ?_) Subset.rfl
    by_cases hyB₁ : y ∈ B ∩ E₁
    · obtain ⟨x, hx⟩ := mem_iUnion.mp hyW
      obtain ⟨m, hm, hyR⟩ := mem_iUnion₂.mp hx
      have hyIm : y ∈ I m := (hB_cone_iff x hm hyR).mp hyB₁.1
      have hycl := (hsafe m).subset_dual_closure_inter hdj (hun.trans hE) hsep ⟨hyIm, hyB₁.2⟩
      have hy_not : y ∉ properClosure M (I m) ∩ E₁ :=
        fun h ↦ (mem_properClosure_iff.mp h.1).2 hyIm
      have hYm_ind : N✶.Indep (properClosure M (I m) ∩ E₁) :=
        (coindep_def.mp (coindep_properClosure_of_isFeasible (hI m).isFeasible)).subset
          inter_subset_left
      have hC := hYm_ind.fundCircuit_isCircuit hycl hy_not
      have hsub : N✶.fundCircuit y (properClosure M (I m) ∩ E₁) \ {y} ⊆ W \ (B ∩ E₁) := by
        intro w ⟨hwC, hwy⟩
        have hwYI := (N✶.fundCircuit_subset_insert y _ hwC).resolve_left hwy
        have harc : mixedExchangeArc M N E₀ E₁ (I m) y w :=
          (mixedExchangeArc_iff_of_mem_right hdj hyIm hyB₁.2).mpr ⟨hycl, hwC, hwy⟩
        have hwR := mem_mixedExchangeReachable_of_arc hE (hI m).subset_ground_left hyR harc
        have hwW : w ∈ W := mem_iUnion.mpr ⟨x, mem_iUnion₂.mpr ⟨m, hm, hwR⟩⟩
        have hwB : w ∉ B := fun hwB ↦
          (mem_properClosure_iff.mp hwYI.1).2 ((hB_cone_iff x hm hwR).mp hwB)
        exact ⟨hwW, fun h ↦ hwB h.1⟩
      exact N✶.closure_subset_closure hsub
        (hC.mem_closure_sdiff_singleton_of_mem (N✶.mem_fundCircuit y _))
    · exact N✶.mem_closure_of_mem' ⟨hyW, hyB₁⟩ (hWN hyW)
  have hsep_con : (N.contractTo W).IsSeparator (W ∩ E₀) := by
    have hsep_dual : (N.contractTo W)✶.IsSeparator (E₀ ∩ W) := by
      rw [contractTo_dual_of_subset hWN]
      exact hsep.dual.restrict (by rw [dual_ground]; exact hWN)
    rw [dual_isSeparator_iff, inter_comm] at hsep_dual
    exact hsep_dual
  have hB₀_indN : (N.contractTo W).Indep (B ∩ E₀) := by
    rw [contractTo_def]
    obtain ⟨B₀, hB₀⟩ := N.exists_isBasis (N.E \ W) sdiff_subset
    rw [hB₀.isBasis'.contract_indep_iff]
    refine ⟨by_contra fun hnot_ind ↦ ?_,
      disjoint_left.mpr fun _ hznotW hzB ↦ hznotW.2 hzB.1.1⟩
    obtain ⟨C, hC_sub, hC⟩ := ((not_indep_iff (union_subset
      (inter_subset_left.trans (inter_subset_left.trans hWN))
      hB₀.indep.subset_ground)).mp hnot_ind).exists_isCircuit_subset
    obtain ⟨e₀, he₀C, he₀B⟩ : (C ∩ (B ∩ E₀)).Nonempty := nonempty_iff_ne_empty.mpr fun hemp ↦
      hC.not_indep (hB₀.indep.subset fun z hzC ↦ (hC_sub hzC).elim
        (fun hzB ↦ False.elim (eq_empty_iff_forall_notMem.mp hemp z ⟨hzC, hzB⟩)) id)
    have hCE₀ : C ⊆ E₀ := isCircuit_subset_of_mem_separator hsep hC he₀C he₀B.2
    have hCfin : C.Finite := ((restrict_isCircuit_iff hE₀_N).mpr ⟨hC, hCE₀⟩).finite
    obtain ⟨x, hx⟩ := mem_iUnion.mp he₀B.1.1
    obtain ⟨m₁, hm₁, he₀R₁⟩ := mem_iUnion₂.mp hx
    obtain ⟨m₂, hm₂⟩ := hB_fin_sub (hCfin.inter_of_left B) inter_subset_right
    have hCsdiff_U : C \ B ⊆ ⋃ n, N.closure (I n) ∩ E₀ := fun z ⟨hzC, hzB⟩ ↦ by
      have hz_notW : z ∈ N.E \ W :=
        hB₀.subset ((hC_sub hzC).resolve_left fun hzB₀ ↦ hzB hzB₀.1)
      have hzU : z ∈ U := by_contra fun hzU ↦ hz_notW.2 (hXW ⟨hCE₀ hzC, hzU⟩)
      obtain ⟨n, hn⟩ := mem_iUnion.mp hzU
      exact mem_iUnion.mpr ⟨n, hn, hCE₀ hzC⟩
    obtain ⟨m₃, hm₃⟩ := exists_subset_of_finite_subset_iUnion_monotone hCfin.sdiff hmono hCsdiff_U
    let n := max m₁ (max m₂ m₃)
    have hn₁ : m₁ ≤ n := le_max_left _ _
    have hn₂ : m₂ ≤ n := (le_max_left m₂ m₃).trans (le_max_right _ _)
    have hn₃ : m₃ ≤ n := (le_max_right m₂ m₃).trans (le_max_right _ _)
    have he₀Rn := (hstab x hm₁ hn₁).2.2 he₀R₁
    have hCB_In : C ∩ B ⊆ I n := hm₂ n hn₂
    have he₀In : e₀ ∈ I n := hCB_In ⟨he₀C, he₀B.1⟩
    have hC_cl_In : C ⊆ N.closure (I n) := fun z hzC ↦ (em (z ∈ B)).elim
      (fun hzB ↦ N.mem_closure_of_mem' (hCB_In ⟨hzC, hzB⟩)
        ((hI n).subset_ground_right (hCB_In ⟨hzC, hzB⟩)))
      fun hzB ↦ (hmono hn₃ (hm₃ ⟨hzC, hzB⟩)).1
    obtain ⟨f, ⟨hfC, hfIn⟩, he₀_fC⟩ :=
      exists_mem_fundCircuit_of_subset_closure (hI n).indep_right hC hC_cl_In ⟨he₀In, he₀C⟩
    have hf_notW : f ∈ N.E \ W := hB₀.subset ((hC_sub hfC).resolve_left
      fun hfB₀ ↦ hfIn (hCB_In ⟨hfC, hfB₀.1⟩))
    have harc : mixedExchangeArc M N E₀ E₁ (I n) e₀ f :=
      (mixedExchangeArc_iff_of_mem_left hdj he₀In he₀B.2).mpr
        ⟨⟨hf_notW.1, hfIn⟩, hC_cl_In hfC, he₀_fC⟩
    exact hf_notW.2 (mem_iUnion.mpr ⟨x, mem_iUnion₂.mpr ⟨n, hm₁.trans hn₁,
      mem_mixedExchangeReachable_of_arc hE (hI n).subset_ground_left he₀Rn harc⟩⟩)
  have hB_indN : (N.contractTo W).Indep B := by
    have h1 : B ∩ (W ∩ E₀) = B ∩ E₀ := by
      ext z; simp only [mem_inter_iff]
      exact ⟨fun ⟨hB, _, hE₀'⟩ ↦ ⟨hB, hE₀'⟩, fun ⟨hB, hE₀'⟩ ↦ ⟨hB, hB.1, hE₀'⟩⟩
    have h2 : B \ (W ∩ E₀) = B ∩ E₁ := by
      ext z; simp only [mem_sdiff, mem_inter_iff]
      refine ⟨fun ⟨hzB, hzWE₀⟩ ↦ ⟨hzB, ?_⟩,
        fun ⟨hzB, hzE₁⟩ ↦ ⟨hzB, fun ⟨_, hzE₀⟩ ↦ hdj.notMem_of_mem_left hzE₀ hzE₁⟩⟩
      exact (hun.symm ▸ hWM hzB.1).resolve_left fun hzE₀ ↦ hzWE₀ ⟨hzB.1, hzE₀⟩
    exact hsep_con.indep_iff.mpr ⟨h1 ▸ hB₀_indN, h2 ▸ hB₁_indN⟩
  have htriv := hcond.isTrivialWave_of_isWave ⟨hWM, hWN, B, hB_baseM, hB_indN⟩
  have hX_clN : X ⊆ N.closure (N.E \ X) :=
    hcond.hasWaveCondition.subset_closure_diff_of_loops fun _ hy ↦ htriv.isLoop (hXW hy)
  have hX_clE₀ : X ⊆ N.closure (E₀ \ X) := fun x hxX ↦ by
    have hcl := closure_inter_left_inter hsep (N.E \ X)
    have heq : (N.E \ X) ∩ E₀ = E₀ \ X := by
      ext z; simp only [mem_inter_iff, mem_sdiff]
      exact ⟨fun ⟨⟨_, hX⟩, hE₀'⟩ ↦ ⟨hE₀', hX⟩, fun ⟨hE₀', hX⟩ ↦ ⟨⟨hE₀_N hE₀', hX⟩, hE₀'⟩⟩
    rw [heq] at hcl
    exact (hcl.symm.subset ⟨hX_clN hxX, hxX.1⟩).1
  obtain ⟨x, hxX⟩ := hX_ne
  have hx_not : x ∉ E₀ \ X := fun h ↦ h.2 hxX
  obtain ⟨C, hC_sub, hC, hxC⟩ := (mem_closure_iff_exists_isCircuit hx_not).mp (hX_clE₀ hxX)
  have hCE₀ : C ⊆ E₀ := hC_sub.trans (insert_subset hxX.1 sdiff_subset)
  have hCfin : C.Finite := ((restrict_isCircuit_iff hE₀_N).mpr ⟨hC, hCE₀⟩).finite
  have hCsdiff_U : C \ {x} ⊆ ⋃ n, N.closure (I n) ∩ E₀ := fun z ⟨hzC, hzx⟩ ↦ by
    have hz := (mem_insert_iff.mp (hC_sub hzC)).resolve_left hzx
    obtain ⟨n, hn⟩ := mem_iUnion.mp (by_contra fun hzU ↦ hz.2 ⟨hz.1, hzU⟩ : z ∈ U)
    exact mem_iUnion.mpr ⟨n, hn, hz.1⟩
  obtain ⟨n₀, hn₀⟩ := exists_subset_of_finite_subset_iUnion_monotone hCfin.sdiff hmono hCsdiff_U
  exact hxX.2 (mem_iUnion.mpr ⟨n₀, closure_subset_closure_of_subset_closure
    (hn₀.trans inter_subset_left) (hC.mem_closure_sdiff_singleton_of_mem hxC)⟩)

end KeyLemmaProof

end Papers.arxiv_2103_14881
