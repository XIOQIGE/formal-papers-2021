module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Bottazzi, Mikhail G. Katz,
   "Infinitesimals via Cauchy sequences: Refining the classical equivalence", arXiv:2106.00229
   (v1), https://arxiv.org/abs/2106.00229, DOI: https://doi.org/10.1515/math-2021-0048. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Saturation.SIntegrability
public import PaperLib.Order.Filter.BoundedUltralimit
public import Papers.arxiv_2106_00229.Defs
public import Papers.arxiv_2106_00229.PeanoFine

/-!
# Ultrafilter-Refined Cauchy Sequence Quotients and the Shadow Epimorphism

This module formalizes Section 2 of Bottazzi–Katz (`arXiv:2106.00229`), developing the algebraic and
order-theoretic structure of the ultrafilter-refined Cauchy sequence quotient $D_U = C / \!\sim_U$
and its bridges to Peano's ring of *fini* and to the hyperreal ultrapower $\mathbb{R}^{\mathbb{N}} /
U$:

1. **Classical Limit Quotient $(C / \ker \lim) \simeq+* \mathbb{R}$**:
   Injectivity of `constRealCauchyRingHom`, convergence and uniform boundedness of sequences in
   `realCauchySubring`, monotonicity and surjectivity of `cauchyLimRingHom`, and the classical
   quotient isomorphism `realCauchyQuotKerEquivReal`.
2. **Peano *Fini* Bridge and Ordered Domain $D_U = C / \!\sim_U$**:
   Binary induction and ring-homomorphism extensionality for `CauchyUltrafilterQuot U`, refinement
   of Peano's eventual equality (`peanoFine`) under free ultrafilters together with the principal
   counterexample at `pure 0`, lattice preservation for `toGermRingHom`, the ordered embedding
   `toGermOrderRingHom`, constant embeddings `constCauchyQuotOrderRingHom` and
   `germConstOrderRingHom`, and the embedding `toFiniteHyperreal` into finite hyperreals.
3. **Shadow Epimorphism $\mathbf{sh} : D_U \to \mathbb{R}$ and Standard Part Compatibility**:
   Sharp nonprincipality criterion `forall_cauchyUltrafilter_lim_eq_iff_isFree`, bundled shadow
   homomorphisms `shadowOrderRingHom` and `shadowRingHom`, factorization of `cauchyLimRingHom`, and
   agreement of `shadowRingHom` with both `Ultrafilter.st` and `ArchimedeanClass.stdPart`.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2106_00229

open Filter Ultrafilter
open scoped Topology

/-! ### 1. Constant Sequences, Boundedness, and the Classical Limit Quotient -/

/-- Function-level coercion of `constRealCauchyRingHom r` to `ℕ → ℝ`. -/
theorem coe_constRealCauchyRingHom (r : ℝ) :
    (constRealCauchyRingHom r : ℕ → ℝ) = Function.const ℕ r := rfl

/-- The constant-sequence embedding `constRealCauchyRingHom` is injective. -/
theorem constRealCauchyRingHom_injective : Function.Injective constRealCauchyRingHom :=
  fun _ _ h ↦ congr_fun (congr_arg Subtype.val h) 0

/-- Injectivity equivalence for `constRealCauchyRingHom`. -/
@[simp] theorem constRealCauchyRingHom_inj {r s : ℝ} :
    constRealCauchyRingHom r = constRealCauchyRingHom s ↔ r = s :=
  constRealCauchyRingHom_injective.eq_iff

/-- A sequence belongs to `realCauchySubring` iff it converges along `Filter.atTop` in `ℝ`. -/
theorem mem_realCauchySubring_iff_exists_tendsto {u : ℕ → ℝ} :
    u ∈ realCauchySubring ↔ ∃ l : ℝ, Filter.Tendsto u Filter.atTop (nhds l) :=
  ⟨cauchySeq_tendsto_of_complete, fun ⟨_, hl⟩ ↦ hl.cauchySeq⟩

/-- Every sequence in `realCauchySubring` has metrically bounded range in `ℝ`. -/
theorem isBounded_range_of_mem_realCauchySubring (u : realCauchySubring) :
    Bornology.IsBounded (Set.range (u : ℕ → ℝ)) :=
  u.2.isBounded_range

/-- Every sequence in `realCauchySubring` is uniformly bounded in absolute value by a natural. -/
theorem exists_abs_le_nat_of_mem_realCauchySubring (u : realCauchySubring) :
    ∃ M : ℕ, ∀ i : ℕ, |(u : ℕ → ℝ) i| ≤ M := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (isBounded_range_of_mem_realCauchySubring u)
  refine ⟨⌈C⌉₊, fun i ↦ ?_⟩
  have hi : ‖(u : ℕ → ℝ) i‖ ≤ C := hC _ ⟨i, rfl⟩
  rw [Real.norm_eq_abs] at hi
  exact hi.trans (Nat.le_ceil C)

/-- Eventual monotonicity of `cauchyLimRingHom` along `Filter.atTop`. -/
theorem cauchyLimRingHom_mono {u v : realCauchySubring}
    (h : ∀ᶠ i in Filter.atTop, (u : ℕ → ℝ) i ≤ (v : ℕ → ℝ) i) :
    cauchyLimRingHom u ≤ cauchyLimRingHom v :=
  le_of_tendsto_of_tendsto (tendsto_cauchyLimRingHom u) (tendsto_cauchyLimRingHom v) h

/-- `cauchyLimRingHom` is a left inverse to `constRealCauchyRingHom`. -/
@[simp] theorem cauchyLimRingHom_comp_constRealCauchyRingHom :
    cauchyLimRingHom.comp constRealCauchyRingHom = RingHom.id ℝ :=
  RingHom.ext cauchyLimRingHom_const

/-- The classical limit ring homomorphism `cauchyLimRingHom` is surjective. -/
theorem cauchyLimRingHom_surjective : Function.Surjective cauchyLimRingHom :=
  fun r ↦ ⟨constRealCauchyRingHom r, cauchyLimRingHom_const r⟩

/-- Two Cauchy sequences have the same limit iff their difference tends to `0`. -/
theorem cauchyLimRingHom_eq_iff_tendsto_sub_zero {u v : realCauchySubring} :
    cauchyLimRingHom u = cauchyLimRingHom v ↔
      Filter.Tendsto (fun i : ℕ ↦ (u : ℕ → ℝ) i - (v : ℕ → ℝ) i) Filter.atTop (nhds 0) := by
  rw [← sub_eq_zero, ← map_sub, cauchyLimRingHom_eq_iff_tendsto]
  rfl

/-- A Cauchy sequence lies in `RingHom.ker cauchyLimRingHom` iff it tends to `0`. -/
theorem mem_ker_cauchyLimRingHom_iff {u : realCauchySubring} :
    u ∈ RingHom.ker cauchyLimRingHom ↔ Filter.Tendsto (u : ℕ → ℝ) Filter.atTop (nhds 0) :=
  RingHom.mem_ker.trans cauchyLimRingHom_eq_iff_tendsto

/-- The classical ring isomorphism $(C / \ker \lim) \simeq+* \mathbb{R}$. -/
def realCauchyQuotKerEquivReal :
    (realCauchySubring ⧸ RingHom.ker cauchyLimRingHom) ≃+* ℝ :=
  RingHom.quotientKerEquivOfSurjective cauchyLimRingHom_surjective

/-- Definitional unfolding of `realCauchyQuotKerEquivReal`. -/
theorem realCauchyQuotKerEquivReal_def :
    realCauchyQuotKerEquivReal =
      RingHom.quotientKerEquivOfSurjective cauchyLimRingHom_surjective := rfl

/-- Evaluating `realCauchyQuotKerEquivReal` on a residue class returns its classical limit. -/
@[simp] theorem realCauchyQuotKerEquivReal_mk (u : realCauchySubring) :
    realCauchyQuotKerEquivReal (Ideal.Quotient.mk (RingHom.ker cauchyLimRingHom) u) =
      cauchyLimRingHom u := rfl

/-- The inverse of `realCauchyQuotKerEquivReal` sends `r : ℝ` to the class of the constant `r`. -/
@[simp] theorem realCauchyQuotKerEquivReal_symm_apply (r : ℝ) :
    realCauchyQuotKerEquivReal.symm r =
      Ideal.Quotient.mk (RingHom.ker cauchyLimRingHom) (constRealCauchyRingHom r) := by
  apply realCauchyQuotKerEquivReal.injective
  rw [RingEquiv.apply_symm_apply, realCauchyQuotKerEquivReal_mk, cauchyLimRingHom_const]

/-! ### 2. Quotient Extensionality and Peano *Fini* Bridge -/

@[elab_as_elim]
private theorem cauchyQuot_inductionOn {U : Ultrafilter ℕ}
    {motive : CauchyUltrafilterQuot U → Prop} (x : CauchyUltrafilterQuot U)
    (h : ∀ u : realCauchySubring, motive (cauchyQuotMk U u)) : motive x := by
  obtain ⟨u, rfl⟩ := cauchyQuotMk_surjective U x
  exact h u

/-- Ring homomorphisms out of `CauchyUltrafilterQuot U` are determined on `cauchyQuotMk U`. -/
@[ext] theorem cauchyQuot_hom_ext {U : Ultrafilter ℕ} {R : Type*} [NonAssocSemiring R]
    {f g : CauchyUltrafilterQuot U →+* R}
    (h : f.comp (cauchyQuotMk U) = g.comp (cauchyQuotMk U)) : f = g :=
  DFunLike.ext _ _ <| (cauchyQuotMk_surjective U).forall.mpr fun u ↦ RingHom.congr_fun h u

private lemma finite_indicator_one_eventuallyEq_zero {s : Set ℕ} (hs : s.Finite) :
    (s.indicator fun _ : ℕ ↦ (1 : ℝ)) =ᶠ[Filter.atTop] 0 := by
  rw [EventuallyEq, ← Nat.cofinite_eq_atTop, Filter.eventually_cofinite]
  refine hs.subset fun i hi ↦ ?_
  by_contra his
  exact hi (Set.indicator_of_notMem his _)

private lemma finite_indicator_one_tendsto_zero {s : Set ℕ} (hs : s.Finite) :
    Filter.Tendsto (s.indicator fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 0) :=
  tendsto_const_nhds.congr' (finite_indicator_one_eventuallyEq_zero hs).symm

/-- For a free ultrafilter `U`, equal `Filter.atTop` germs project to equal elements of `D_U`. -/
theorem cauchyQuotMk_eq_of_germ_atTop_eq {U : Ultrafilter ℕ} (hU : U.IsFree)
    {u v : realCauchySubring}
    (h : ((u : ℕ → ℝ) : Filter.Germ (Filter.atTop : Filter ℕ) ℝ) =
      ((v : ℕ → ℝ) : Filter.Germ (Filter.atTop : Filter ℕ) ℝ)) :
    cauchyQuotMk U u = cauchyQuotMk U v :=
  cauchyQuotMk_eq_iff.mpr (hU.le_atTop (Filter.Germ.coe_eq.mp h))

/-- Equality of `Filter.atTop` germs implies equality in `D_U` for all Cauchy sequences iff `U` is
free. -/
theorem forall_germ_atTop_eq_imp_cauchyQuotMk_eq_iff_isFree (U : Ultrafilter ℕ) :
    (∀ u v : realCauchySubring,
      ((u : ℕ → ℝ) : Filter.Germ (Filter.atTop : Filter ℕ) ℝ) =
        ((v : ℕ → ℝ) : Filter.Germ (Filter.atTop : Filter ℕ) ℝ) →
      cauchyQuotMk U u = cauchyQuotMk U v) ↔ U.IsFree := by
  refine ⟨fun h ↦ (isFree_iff_notMem_of_finite U).mpr fun s hs hsU ↦ ?_,
    fun hU _ _ huv ↦ cauchyQuotMk_eq_of_germ_atTop_eq hU huv⟩
  let u : realCauchySubring :=
    ⟨s.indicator fun _ : ℕ ↦ (1 : ℝ), (finite_indicator_one_tendsto_zero hs).cauchySeq⟩
  have hgerm : ((u : ℕ → ℝ) : Filter.Germ (Filter.atTop : Filter ℕ) ℝ) =
      (((0 : realCauchySubring) : ℕ → ℝ) : Filter.Germ (Filter.atTop : Filter ℕ) ℝ) :=
    Filter.Germ.coe_eq.mpr (finite_indicator_one_eventuallyEq_zero hs)
  have hu0 : {i : ℕ | (u : ℕ → ℝ) i = 0} ∈ U :=
    cauchyQuotMk_eq_zero_iff.mp (by simpa only [map_zero] using h u 0 hgerm)
  have hempty : (∅ : Set ℕ) ∈ (U : Filter ℕ) := by
    refine Filter.mem_of_superset (Filter.inter_mem hsU hu0) ?_
    rintro i ⟨his, hi0⟩
    have h10 : (1 : ℝ) = 0 := by
      change s.indicator (fun _ : ℕ ↦ (1 : ℝ)) i = 0 at hi0
      rwa [Set.indicator_of_mem his] at hi0
    exact (one_ne_zero h10).elim
  exact U.neBot.ne (Filter.empty_mem_iff_bot.mp hempty)

/-- Counterexample at `pure 0`: Cauchy sequences with equal `atTop` germs can differ in `D_U`. -/
theorem exists_germ_atTop_eq_and_cauchyQuotMk_pure_zero_ne :
    ∃ u v : realCauchySubring,
      ((u : ℕ → ℝ) : Filter.Germ (Filter.atTop : Filter ℕ) ℝ) =
        ((v : ℕ → ℝ) : Filter.Germ (Filter.atTop : Filter ℕ) ℝ) ∧
      cauchyQuotMk (pure 0) u ≠ cauchyQuotMk (pure 0) v := by
  by_contra! h
  exact not_isFree_pure (0 : ℕ)
    ((forall_germ_atTop_eq_imp_cauchyQuotMk_eq_iff_isFree (pure 0)).mp h)

/-- For a free ultrafilter `U`, equal Peano *fini* project to equal elements of `D_U`. -/
theorem cauchyQuotMk_eq_of_peanoFine_eq {U : Ultrafilter ℕ} (hU : U.IsFree)
    {u v : realCauchySubring}
    (h : peanoFine (u : ℕ → ℝ) = peanoFine (v : ℕ → ℝ)) :
    cauchyQuotMk U u = cauchyQuotMk U v :=
  cauchyQuotMk_eq_of_germ_atTop_eq hU h

/-- Equality of Peano *fini* implies equality in `D_U` for all Cauchy sequences iff `U` is free. -/
theorem forall_peanoFine_eq_imp_cauchyQuotMk_eq_iff_isFree (U : Ultrafilter ℕ) :
    (∀ u v : realCauchySubring,
      peanoFine (u : ℕ → ℝ) = peanoFine (v : ℕ → ℝ) →
      cauchyQuotMk U u = cauchyQuotMk U v) ↔ U.IsFree :=
  forall_germ_atTop_eq_imp_cauchyQuotMk_eq_iff_isFree U

/-! ### 3. Ordered Embeddings into the Hyperreal Ultrapower and Finite Hyperreals -/

/-- Factorization of `Filter.Germ.coeRingHom` restricted to `realCauchySubring` through `D_U`. -/
theorem toGermRingHom_comp_cauchyQuotMk (U : Ultrafilter ℕ) :
    (toGermRingHom U).comp (cauchyQuotMk U) =
      (Filter.Germ.coeRingHom (U : Filter ℕ)).comp realCauchySubring.subtype := rfl

/-- Characterization of the range of `toGermRingHom U` inside `Filter.Germ (U : Filter ℕ) ℝ`. -/
theorem mem_range_toGermRingHom_iff {U : Ultrafilter ℕ}
    {z : Filter.Germ (U : Filter ℕ) ℝ} :
    z ∈ Set.range (toGermRingHom U) ↔
      ∃ u : realCauchySubring, ((u : ℕ → ℝ) : Filter.Germ (U : Filter ℕ) ℝ) = z :=
  ⟨fun ⟨x, hx⟩ ↦ cauchyQuot_inductionOn x (fun u hu ↦ ⟨u, hu⟩) hx,
    fun ⟨u, hu⟩ ↦ ⟨cauchyQuotMk U u, hu⟩⟩

/-- A sequence germ `[f]_U` lies in `Set.range (toGermRingHom U)` iff `f` agrees `U`-a.e. with a
Cauchy sequence. -/
theorem coe_mem_range_toGermRingHom_iff {U : Ultrafilter ℕ} {f : ℕ → ℝ} :
    (f : Filter.Germ (U : Filter ℕ) ℝ) ∈ Set.range (toGermRingHom U) ↔
      ∃ u : realCauchySubring, {i : ℕ | (u : ℕ → ℝ) i = f i} ∈ U := by
  rw [mem_range_toGermRingHom_iff]
  exact exists_congr fun _ ↦ Filter.Germ.coe_eq

/-- `toGermRingHom U` preserves `max`. -/
@[simp] theorem toGermRingHom_max (U : Ultrafilter ℕ) (x y : CauchyUltrafilterQuot U) :
    toGermRingHom U (max x y) = max (toGermRingHom U x) (toGermRingHom U y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (toGermRingHom_le_iff.mpr h)]
  · rw [max_eq_left h, max_eq_left (toGermRingHom_le_iff.mpr h)]

/-- `toGermRingHom U` preserves `min`. -/
@[simp] theorem toGermRingHom_min (U : Ultrafilter ℕ) (x y : CauchyUltrafilterQuot U) :
    toGermRingHom U (min x y) = min (toGermRingHom U x) (toGermRingHom U y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (toGermRingHom_le_iff.mpr h)]
  · rw [min_eq_right h, min_eq_right (toGermRingHom_le_iff.mpr h)]

/-- `toGermRingHom U` preserves absolute values. -/
@[simp] theorem toGermRingHom_abs (U : Ultrafilter ℕ) (x : CauchyUltrafilterQuot U) :
    toGermRingHom U |x| = |toGermRingHom U x| := by
  rcases le_total 0 x with h | h
  · have h' : 0 ≤ toGermRingHom U x := by
      rw [← map_zero (toGermRingHom U), toGermRingHom_le_iff]; exact h
    rw [abs_of_nonneg h, abs_of_nonneg h']
  · have h' : toGermRingHom U x ≤ 0 := by
      rw [← map_zero (toGermRingHom U), toGermRingHom_le_iff]; exact h
    rw [abs_of_nonpos h, map_neg, abs_of_nonpos h']

/-- The bundled ordered-ring monomorphism $D_U \to \mathbb{R}^{\mathbb{N}} / U$. -/
def toGermOrderRingHom (U : Ultrafilter ℕ) :
    CauchyUltrafilterQuot U →+*o Filter.Germ (U : Filter ℕ) ℝ where
  toRingHom := toGermRingHom U
  monotone' _ _ h := h

/-- Definitional unfolding of `toGermOrderRingHom`. -/
theorem toGermOrderRingHom_def (U : Ultrafilter ℕ) :
    toGermOrderRingHom U = ⟨toGermRingHom U, fun _ _ h ↦ h⟩ := rfl

/-- Applying `toGermOrderRingHom U` agrees with `toGermRingHom U`. -/
@[simp] theorem toGermOrderRingHom_apply (U : Ultrafilter ℕ) (x : CauchyUltrafilterQuot U) :
    toGermOrderRingHom U x = toGermRingHom U x := rfl

/-- Coercing `toGermOrderRingHom U` to a `RingHom` recovers `toGermRingHom U`. -/
theorem coe_toGermOrderRingHom (U : Ultrafilter ℕ) :
    (toGermOrderRingHom U : CauchyUltrafilterQuot U →+* Filter.Germ (U : Filter ℕ) ℝ) =
      toGermRingHom U := rfl

/-- `toGermOrderRingHom U` is injective. -/
theorem toGermOrderRingHom_injective (U : Ultrafilter ℕ) :
    Function.Injective (toGermOrderRingHom U) :=
  toGermRingHom_injective U

/-- The canonical ordered-ring embedding $\mathbb{R} \to D_U$ via constant Cauchy sequences. -/
def constCauchyQuotOrderRingHom (U : Ultrafilter ℕ) : ℝ →+*o CauchyUltrafilterQuot U where
  toRingHom := (cauchyQuotMk U).comp constRealCauchyRingHom
  monotone' _ _ h := cauchyQuotMk_le_iff.mpr (Filter.Eventually.of_forall fun _ ↦ h)

/-- Definitional unfolding of `constCauchyQuotOrderRingHom` on ring homomorphisms. -/
theorem constCauchyQuotOrderRingHom_def (U : Ultrafilter ℕ) :
    (constCauchyQuotOrderRingHom U : ℝ →+* CauchyUltrafilterQuot U) =
      (cauchyQuotMk U).comp constRealCauchyRingHom := rfl

/-- Explicit unfolding of `constCauchyQuotOrderRingHom U r`. -/
theorem constCauchyQuotOrderRingHom_apply (U : Ultrafilter ℕ) (r : ℝ) :
    constCauchyQuotOrderRingHom U r = cauchyQuotMk U (constRealCauchyRingHom r) := rfl

/-- Mapping a constant element of $D_U$ into $\mathbb{R}^{\mathbb{N}} / U$ gives `↑r`. -/
@[simp] theorem toGermRingHom_const (U : Ultrafilter ℕ) (r : ℝ) :
    toGermRingHom U (constCauchyQuotOrderRingHom U r) = (r : Filter.Germ (U : Filter ℕ) ℝ) := rfl

/-- `constCauchyQuotOrderRingHom U` is injective. -/
theorem constCauchyQuotOrderRingHom_injective (U : Ultrafilter ℕ) :
    Function.Injective (constCauchyQuotOrderRingHom U) :=
  fun _ _ h ↦ Filter.Germ.const_inj.mp (congr_arg (toGermRingHom U) h)

/-- Injectivity equivalence for `constCauchyQuotOrderRingHom U`. -/
@[simp] theorem constCauchyQuotOrderRingHom_inj {U : Ultrafilter ℕ} {r s : ℝ} :
    constCauchyQuotOrderRingHom U r = constCauchyQuotOrderRingHom U s ↔ r = s :=
  (constCauchyQuotOrderRingHom_injective U).eq_iff

/-- `constCauchyQuotOrderRingHom U` reflects and preserves `≤`. -/
@[simp] theorem constCauchyQuotOrderRingHom_le_iff {U : Ultrafilter ℕ} {r s : ℝ} :
    constCauchyQuotOrderRingHom U r ≤ constCauchyQuotOrderRingHom U s ↔ r ≤ s := by
  rw [← toGermRingHom_le_iff, toGermRingHom_const, toGermRingHom_const, Filter.Germ.const_le_iff]

/-- `constCauchyQuotOrderRingHom U` reflects and preserves `<`. -/
@[simp] theorem constCauchyQuotOrderRingHom_lt_iff {U : Ultrafilter ℕ} {r s : ℝ} :
    constCauchyQuotOrderRingHom U r < constCauchyQuotOrderRingHom U s ↔ r < s := by
  rw [← toGermRingHom_lt_iff, toGermRingHom_const, toGermRingHom_const, Filter.Germ.const_lt_iff]

/-- `constCauchyQuotOrderRingHom U` commutes with absolute values. -/
theorem constCauchyQuotOrderRingHom_abs (U : Ultrafilter ℕ) (r : ℝ) :
    constCauchyQuotOrderRingHom U |r| = |constCauchyQuotOrderRingHom U r| := by
  apply toGermRingHom_injective U
  rw [toGermRingHom_const, toGermRingHom_abs, toGermRingHom_const, Filter.Germ.const_abs]

/-- The canonical ordered-ring embedding of `ℝ` as constant germs along `U`. -/
def germConstOrderRingHom (U : Ultrafilter ℕ) : ℝ →+*o Filter.Germ (U : Filter ℕ) ℝ :=
  (toGermOrderRingHom U).comp (constCauchyQuotOrderRingHom U)

/-- Definitional unfolding of `germConstOrderRingHom`. -/
theorem germConstOrderRingHom_def (U : Ultrafilter ℕ) :
    germConstOrderRingHom U = (toGermOrderRingHom U).comp (constCauchyQuotOrderRingHom U) := rfl

/-- Evaluating `germConstOrderRingHom U` at `r : ℝ` returns the constant germ `↑r`. -/
@[simp] theorem germConstOrderRingHom_apply (U : Ultrafilter ℕ) (r : ℝ) :
    germConstOrderRingHom U r = (r : Filter.Germ (U : Filter ℕ) ℝ) := rfl

/-- Every element of `CauchyUltrafilterQuot U` maps to a finite hyperreal germ. -/
theorem archimedeanClassMk_toGermRingHom_nonneg (U : Ultrafilter ℕ)
    (x : CauchyUltrafilterQuot U) : 0 ≤ ArchimedeanClass.mk (toGermRingHom U x) := by
  induction x using cauchyQuot_inductionOn with | h u
  obtain ⟨M, hM⟩ := exists_abs_le_nat_of_mem_realCauchySubring u
  have hlo : germConstOrderRingHom U (-(M : ℝ)) ≤ toGermRingHom U (cauchyQuotMk U u) :=
    Filter.Germ.coe_le.mpr (Filter.Eventually.of_forall fun i ↦ (abs_le.mp (hM i)).1)
  have hhi : toGermRingHom U (cauchyQuotMk U u) ≤ germConstOrderRingHom U (M : ℝ) :=
    Filter.Germ.coe_le.mpr (Filter.Eventually.of_forall fun i ↦ (abs_le.mp (hM i)).2)
  exact ArchimedeanClass.mk_nonneg_of_le_of_le_of_archimedean (germConstOrderRingHom U) hlo hhi

/-- The canonical injective ordered-ring homomorphism from $D_U$ into finite hyperreals. -/
def toFiniteHyperreal (U : Ultrafilter ℕ) :
    CauchyUltrafilterQuot U →+*o
      ArchimedeanClass.FiniteElement (Filter.Germ (U : Filter ℕ) ℝ) where
  toFun x :=
    ArchimedeanClass.FiniteElement.mk (toGermRingHom U x)
      (archimedeanClassMk_toGermRingHom_nonneg U x)
  map_zero' := ArchimedeanClass.FiniteElement.ext (map_zero _)
  map_one' := ArchimedeanClass.FiniteElement.ext (map_one _)
  map_add' x y := ArchimedeanClass.FiniteElement.ext (map_add _ x y)
  map_mul' x y := ArchimedeanClass.FiniteElement.ext (map_mul _ x y)
  monotone' _ _ h := h

/-- Underlying-function unfolding of `toFiniteHyperreal`. -/
theorem toFiniteHyperreal_def (U : Ultrafilter ℕ) (x : CauchyUltrafilterQuot U) :
    toFiniteHyperreal U x =
      ArchimedeanClass.FiniteElement.mk (toGermRingHom U x)
        (archimedeanClassMk_toGermRingHom_nonneg U x) := rfl

/-- Coercing `toFiniteHyperreal U x` to `Filter.Germ (U : Filter ℕ) ℝ` gives `toGermRingHom U x`. -/
@[simp] theorem val_toFiniteHyperreal (U : Ultrafilter ℕ) (x : CauchyUltrafilterQuot U) :
    (toFiniteHyperreal U x).1 = toGermRingHom U x := rfl

/-- The ordered-ring homomorphism `toFiniteHyperreal U` into finite hyperreals is injective. -/
theorem toFiniteHyperreal_injective (U : Ultrafilter ℕ) :
    Function.Injective (toFiniteHyperreal U) :=
  fun _ _ h ↦ toGermRingHom_injective U (congr_arg Subtype.val h)

/-- Injectivity equivalence for `toFiniteHyperreal U`. -/
@[simp] theorem toFiniteHyperreal_inj {U : Ultrafilter ℕ} {x y : CauchyUltrafilterQuot U} :
    toFiniteHyperreal U x = toFiniteHyperreal U y ↔ x = y :=
  (toFiniteHyperreal_injective U).eq_iff

/-- `toFiniteHyperreal U` reflects and preserves `≤`. -/
@[simp] theorem toFiniteHyperreal_le_iff {U : Ultrafilter ℕ} {x y : CauchyUltrafilterQuot U} :
    toFiniteHyperreal U x ≤ toFiniteHyperreal U y ↔ x ≤ y := Iff.rfl

/-- `toFiniteHyperreal U` reflects and preserves `<`. -/
@[simp] theorem toFiniteHyperreal_lt_iff {U : Ultrafilter ℕ} {x y : CauchyUltrafilterQuot U} :
    toFiniteHyperreal U x < toFiniteHyperreal U y ↔ x < y := Iff.rfl

/-- Surjectivity characterization of `toFiniteHyperreal U` via `Set.range (toGermRingHom U)`. -/
theorem surjective_toFiniteHyperreal_iff {U : Ultrafilter ℕ} :
    Function.Surjective (toFiniteHyperreal U) ↔
      ∀ z : Filter.Germ (U : Filter ℕ) ℝ,
        0 ≤ ArchimedeanClass.mk z → z ∈ Set.range (toGermRingHom U) := by
  refine ⟨fun h z hz ↦ ?_, fun h y ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h ⟨z, hz⟩
    exact ⟨x, congr_arg Subtype.val hx⟩
  · obtain ⟨x, hx⟩ := h y.1 y.2
    exact ⟨x, ArchimedeanClass.FiniteElement.ext hx⟩

/-! ### 4. Shadow Epimorphism $\mathbf{sh} : D_U \to \mathbb{R}$ and Standard Part Compatibility -/

/-- Equivalent Cauchy sequences modulo `U` always have equal classical limits iff `U` is free. -/
theorem forall_cauchyUltrafilter_lim_eq_iff_isFree (U : Ultrafilter ℕ) :
    (∀ u v : realCauchySubring,
      cauchyQuotMk U u = cauchyQuotMk U v → cauchyLimRingHom u = cauchyLimRingHom v) ↔
      U.IsFree := by
  refine ⟨fun h ↦ (isFree_iff_notMem_of_finite U).mpr fun s hs hsU ↦ ?_,
    fun hU u v huv ↦ ?_⟩
  · have h_tendsto := finite_indicator_one_tendsto_zero hs
    let u : realCauchySubring := ⟨s.indicator fun _ : ℕ ↦ (1 : ℝ), h_tendsto.cauchySeq⟩
    have hquot : cauchyQuotMk U u = cauchyQuotMk U (constRealCauchyRingHom 1) := by
      refine cauchyQuotMk_eq_iff.mpr (Filter.mem_of_superset hsU fun i his ↦ ?_)
      change s.indicator (fun _ : ℕ ↦ (1 : ℝ)) i = 1
      exact Set.indicator_of_mem his _
    have hlim0 : cauchyLimRingHom u = 0 := cauchyLimRingHom_eq_iff_tendsto.mpr h_tendsto
    have h01 : (0 : ℝ) = 1 := by
      simpa only [hlim0, cauchyLimRingHom_const] using h u (constRealCauchyRingHom 1) hquot
    exact zero_ne_one h01
  · have hu : (U : Filter ℕ).limUnder (u : ℕ → ℝ) = cauchyLimRingHom u :=
      hU.limUnder_eq_of_tendsto_atTop (tendsto_cauchyLimRingHom u)
    have hv : (U : Filter ℕ).limUnder (v : ℕ → ℝ) = cauchyLimRingHom v :=
      hU.limUnder_eq_of_tendsto_atTop (tendsto_cauchyLimRingHom v)
    rw [← hu, ← hv]
    exact limUnder_congr_sets (cauchyQuotMk_eq_iff.mp huv)

/-- The bundled ordered-ring shadow epimorphism $\mathbf{sh} : D_U \to \mathbb{R}$ for free `U`. -/
def shadowOrderRingHom (U : Ultrafilter ℕ) (hU : U.IsFree) :
    CauchyUltrafilterQuot U →+*o ℝ where
  toRingHom :=
    (cauchyUltrafilterRingCon U).lift cauchyLimRingHom fun u v huv ↦
      (forall_cauchyUltrafilter_lim_eq_iff_isFree U).mpr hU u v (cauchyQuotMk_eq_iff.mpr huv)
  monotone' x y hxy := by
    induction x using cauchyQuot_inductionOn with | h u
    induction y using cauchyQuot_inductionOn with | h v
    exact le_of_tendsto_of_tendsto
      ((tendsto_cauchyLimRingHom u).mono_left hU.le_atTop)
      ((tendsto_cauchyLimRingHom v).mono_left hU.le_atTop)
      (cauchyQuotMk_le_iff.mp hxy)

/-- The shadow ring homomorphism $\mathbf{sh} : D_U \to \mathbb{R}$ for a free ultrafilter `U`. -/
def shadowRingHom (U : Ultrafilter ℕ) (hU : U.IsFree) : CauchyUltrafilterQuot U →+* ℝ :=
  (shadowOrderRingHom U hU).toRingHom

/-- Definitional unfolding of `shadowOrderRingHom` on ring homomorphisms. -/
theorem shadowOrderRingHom_def (U : Ultrafilter ℕ) (hU : U.IsFree) :
    (shadowOrderRingHom U hU : CauchyUltrafilterQuot U →+* ℝ) = shadowRingHom U hU := rfl

/-- Definitional unfolding of `shadowRingHom`. -/
theorem shadowRingHom_def (U : Ultrafilter ℕ) (hU : U.IsFree) :
    shadowRingHom U hU = (shadowOrderRingHom U hU).toRingHom := rfl

/-- Applying `shadowOrderRingHom U hU` reduces to `shadowRingHom U hU`. -/
@[simp] theorem shadowOrderRingHom_apply (U : Ultrafilter ℕ) (hU : U.IsFree)
    (x : CauchyUltrafilterQuot U) :
    shadowOrderRingHom U hU x = shadowRingHom U hU x := rfl

/-- On `cauchyQuotMk U u`, `shadowRingHom` returns `cauchyLimRingHom u`. -/
@[simp] theorem shadowRingHom_cauchyQuotMk (U : Ultrafilter ℕ) (hU : U.IsFree)
    (u : realCauchySubring) :
    shadowRingHom U hU (cauchyQuotMk U u) = cauchyLimRingHom u := rfl

/-- On embedded real constants, `shadowRingHom` acts as the identity. -/
@[simp] theorem shadowRingHom_const (U : Ultrafilter ℕ) (hU : U.IsFree) (r : ℝ) :
    shadowRingHom U hU (constCauchyQuotOrderRingHom U r) = r :=
  cauchyLimRingHom_const r

/-- Monotonicity of `shadowRingHom U hU`. -/
theorem shadowRingHom_mono {U : Ultrafilter ℕ} (hU : U.IsFree)
    {x y : CauchyUltrafilterQuot U} (h : x ≤ y) :
    shadowRingHom U hU x ≤ shadowRingHom U hU y :=
  (shadowOrderRingHom U hU).monotone' h

/-- Factorization of `cauchyLimRingHom` through $C \to D_U \xrightarrow{\mathbf{sh}} \mathbb{R}$. -/
theorem shadowRingHom_comp_cauchyQuotMk (U : Ultrafilter ℕ) (hU : U.IsFree) :
    (shadowRingHom U hU).comp (cauchyQuotMk U) = cauchyLimRingHom := rfl

/-- The shadow homomorphism $\mathbf{sh} : D_U \to \mathbb{R}$ is surjective. -/
theorem shadowRingHom_surjective (U : Ultrafilter ℕ) (hU : U.IsFree) :
    Function.Surjective (shadowRingHom U hU) :=
  fun r ↦ ⟨constCauchyQuotOrderRingHom U r, shadowRingHom_const U hU r⟩

/-- A hyperreal germ `z : Filter.Germ (U : Filter ℕ) ℝ` is nearstandard iff it is finite. -/
theorem mem_nearstandard_real_iff_archimedeanClassMk_nonneg (U : Ultrafilter ℕ)
    (z : Filter.Germ (U : Filter ℕ) ℝ) :
    z ∈ U.nearstandard ℝ ↔ 0 ≤ ArchimedeanClass.mk z := by
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · obtain ⟨C, hC⟩ := (PaperLib.Ultrafilter.mem_nearstandard_real_iff_exists_abs_le U).mp hz
    obtain ⟨hlo, hhi⟩ := abs_le.mp hC
    have hlo' : germConstOrderRingHom U (-C) ≤ z := by rwa [map_neg, germConstOrderRingHom_apply]
    exact ArchimedeanClass.mk_nonneg_of_le_of_le_of_archimedean (germConstOrderRingHom U) hlo' hhi
  · obtain ⟨a, ha⟩ := ArchimedeanClass.exists_int_le_of_mk_nonneg hz
    obtain ⟨b, hb⟩ := ArchimedeanClass.exists_int_ge_of_mk_nonneg hz
    rw [← map_intCast (germConstOrderRingHom U) a, germConstOrderRingHom_apply] at ha
    rw [← map_intCast (germConstOrderRingHom U) b, germConstOrderRingHom_apply] at hb
    exact PaperLib.Ultrafilter.mem_nearstandard_real_of_le U ha hb

/-- On every finite hyperreal germ `z`, `U.st z` agrees with `ArchimedeanClass.stdPart z`. -/
theorem st_eq_stdPart_of_archimedeanClassMk_nonneg (U : Ultrafilter ℕ)
    {z : Filter.Germ (U : Filter ℕ) ℝ} (hz : 0 ≤ ArchimedeanClass.mk z) :
    U.st z = ArchimedeanClass.stdPart z := by
  have hz_ns : z ∈ U.nearstandard ℝ :=
    (mem_nearstandard_real_iff_archimedeanClassMk_nonneg U z).mpr hz
  have hmonad := (PaperLib.Ultrafilter.mem_monadSet_real_iff_lt U).mp (st_mem_monadSet U hz_ns)
  symm
  refine ArchimedeanClass.stdPart_eq (germConstOrderRingHom U) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
  · have hlt := (abs_sub_lt_iff.mp (hmonad (U.st z - s) (sub_pos.mpr hs))).2
    have hsub : (((U.st z : ℝ) : Filter.Germ (U : Filter ℕ) ℝ) -
        ((U.st z - s : ℝ) : Filter.Germ (U : Filter ℕ) ℝ)) = germConstOrderRingHom U s := by
      rw [← germConstOrderRingHom_apply, ← germConstOrderRingHom_apply,
        ← map_sub (germConstOrderRingHom U), sub_sub_cancel]
    exact (hsub ▸ sub_lt_comm.mp hlt).le
  · have hlt := (abs_sub_lt_iff.mp (hmonad (s - U.st z) (sub_pos.mpr hs))).1
    have hadd : (((s - U.st z : ℝ) : Filter.Germ (U : Filter ℕ) ℝ) +
        ((U.st z : ℝ) : Filter.Germ (U : Filter ℕ) ℝ)) = germConstOrderRingHom U s := by
      rw [← germConstOrderRingHom_apply, ← germConstOrderRingHom_apply,
        ← map_add (germConstOrderRingHom U), sub_add_cancel]
    exact (hadd ▸ sub_lt_iff_lt_add.mp hlt).le

/-- Every element of `CauchyUltrafilterQuot U` maps into `U.nearstandard ℝ`. -/
theorem toGermRingHom_mem_nearstandard (U : Ultrafilter ℕ) (x : CauchyUltrafilterQuot U) :
    toGermRingHom U x ∈ U.nearstandard ℝ :=
  (mem_nearstandard_real_iff_archimedeanClassMk_nonneg U _).mpr
    (archimedeanClassMk_toGermRingHom_nonneg U x)

/-- For free `U`, `toGermRingHom U x` lies in the topological monad of `shadowRingHom U hU x`. -/
theorem toGermRingHom_mem_monadSet_shadowRingHom (U : Ultrafilter ℕ) (hU : U.IsFree)
    (x : CauchyUltrafilterQuot U) :
    toGermRingHom U x ∈ U.monadSet (shadowRingHom U hU x) := by
  induction x using cauchyQuot_inductionOn with | h u
  rw [toGermRingHom_cauchyQuotMk, shadowRingHom_cauchyQuotMk, coe_mem_monadSet_iff_tendsto_nhds]
  exact (tendsto_cauchyLimRingHom u).mono_left hU.le_atTop

/-- Compatibility of `shadowRingHom` with `Ultrafilter.st` under `toGermRingHom`. -/
theorem st_toGermRingHom_eq_shadowRingHom (U : Ultrafilter ℕ) (hU : U.IsFree)
    (x : CauchyUltrafilterQuot U) :
    U.st (toGermRingHom U x) = shadowRingHom U hU x :=
  st_of_mem_monadSet U (toGermRingHom_mem_monadSet_shadowRingHom U hU x)

/-- Compatibility of `shadowRingHom` with `ArchimedeanClass.stdPart` under `toGermRingHom`. -/
theorem stdPart_toGermRingHom_eq_shadowRingHom (U : Ultrafilter ℕ) (hU : U.IsFree)
    (x : CauchyUltrafilterQuot U) :
    ArchimedeanClass.stdPart (toGermRingHom U x) = shadowRingHom U hU x := by
  rw [← st_eq_stdPart_of_archimedeanClassMk_nonneg U
    (archimedeanClassMk_toGermRingHom_nonneg U x)]
  exact st_toGermRingHom_eq_shadowRingHom U hU x

end Papers.arxiv_2106_00229

end
