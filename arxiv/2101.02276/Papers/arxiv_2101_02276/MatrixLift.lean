module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hasan M S Shlaka, "Local Systems of Simple
   Locally Finite Associative Algebras", arXiv:2101.02276, https://arxiv.org/abs/2101.02276.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_02276.WedderburnLift
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.RingTheory.Idempotents.Corner.Basic
import TauCeti.RingTheory.Semisimple.Wedderburn.Uniqueness

/-!
# Ideal Sandwiching, Rank Uniqueness, and Matrix-Unit Lifting

Develops the ideal structure, Wedderburn rank uniqueness, matrix-unit lifting, and maximal-ideal
extension properties of a finite-dimensional non-unital `F`-algebra `B` over an algebraically
closed field `F`:

- `isMaximalAlgebraIdeal_maxBlockIdeal`: each `D.maxBlockIdeal i` is a maximal algebra ideal.
- `blockIdeal_le_or_le_maxBlockIdeal`: for every algebra ideal `I` of `B` and every block `i`,
  either `D.blockIdeal i ≤ I` or `I ≤ D.maxBlockIdeal i`.
- `exists_le_maxBlockIdeal_of_ne_top` & `eq_maxBlockIdeal_of_isMaximal`: proper ideals of a
  finite-dimensional perfect algebra lie inside some `D.maxBlockIdeal i`, and maximal ideals
  equal some `D.maxBlockIdeal i`.
- `exists_maximal_avoiding_subalgebra`: for `A₀ ≤ A₁` finite-dimensional perfect with
  `Nontrivial A₀`, there is a maximal algebra ideal `M` of `A₁` not containing `A₀`.
- `algebraRank_eq_sInf_degree` & `finrank_eq_sq_algebraRank_of_isSimpleRing`: `algebraRank B`
  equals `sInf (Set.range D.degree)`, and `Module.finrank F B = (algebraRank B) ^ 2` when
  `IsSimpleRing B` and `IsPerfectAlgebra B`.
- `exists_simple_subalgebra_of_block`: lifts a Wedderburn block `M_{d_i}(F)` to a simple
  subalgebra `S ≤ B` of dimension `d_i ^ 2`.
- `exists_maximal_comap_perfectCore`: extends a maximal algebra ideal of `perfectCore B` to a
  maximal algebra ideal of `B`.

## Source correspondence

- `arXiv:2101.02276`, Section 4 (`thm:Maximal ideal`, `thm:simple has perfect local`) and
  Section 5 (`1pproperties` (4), `thm:1-perfect local system`, `thm:Conical of large rank`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_02276

open Algebra (AlgebraIdeal)

section BlockIdeals

variable {F : Type*} [Field F]

theorem mem_maxBlockIdeal_iff {B : Type*} [NonUnitalRing B] [Module F B]
    [IsScalarTower F B B] [SMulCommClass F B B]
    (D : FiniteAlgQuotData F B) (i : Fin D.blockCount) (b : B) :
    b ∈ D.maxBlockIdeal i ↔ D.quotHom b i = 0 :=
  D.mem_maxBlockIdeal i

private lemma exists_quotHom_entry_eq_one {B : Type*} [NonUnitalRing B] [Module F B]
    [IsScalarTower F B B] [SMulCommClass F B B]
    (D : FiniteAlgQuotData F B) {I : AlgebraIdeal F B} (i : Fin D.blockCount)
    (hnot : ¬ (I ≤ D.maxBlockIdeal i)) :
    ∃ y ∈ I, D.quotHom y i = 1 := by
  classical
  have hex : ∃ x ∈ I, D.quotHom x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hnot fun x hx ↦ (mem_maxBlockIdeal_iff D i x).mpr (h x hx)
  obtain ⟨x, hxI, hx0⟩ := hex
  let Ji : TwoSidedIdeal (Matrix (Fin (D.degree i)) (Fin (D.degree i)) F) :=
    TwoSidedIdeal.mk' {M : Matrix (Fin (D.degree i)) (Fin (D.degree i)) F |
        ∃ y ∈ I, D.quotHom y i = M}
      ⟨0, I.zero_mem, by simp⟩
      (by
        rintro _ _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
        exact ⟨y₁ + y₂, I.add_mem hy₁ hy₂, by simp⟩)
      (by
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨-y, I.neg_mem hy, by simp⟩)
      (by
        rintro M _ ⟨y, hy, rfl⟩
        obtain ⟨a, ha⟩ := D.quotHom_surjective (Pi.single i M)
        refine ⟨a * y, I.mul_mem_left a hy, ?_⟩
        rw [map_mul, Pi.mul_apply, ha, Pi.single_eq_same])
      (by
        rintro _ M ⟨y, hy, rfl⟩
        obtain ⟨b, hb⟩ := D.quotHom_surjective (Pi.single i M)
        refine ⟨y * b, I.mul_mem_right b hy, ?_⟩
        rw [map_mul, Pi.mul_apply, hb, Pi.single_eq_same])
  have hJi_ne : Ji ≠ ⊥ := by
    intro hbot
    have hxJi : D.quotHom x i ∈ Ji := by
      rw [TwoSidedIdeal.mem_mk']
      exact ⟨x, hxI, rfl⟩
    rw [hbot, TwoSidedIdeal.mem_bot] at hxJi
    exact hx0 hxJi
  have hJi_top : Ji = ⊤ := (eq_bot_or_eq_top Ji).resolve_left hJi_ne
  have h1 : (1 : Matrix (Fin (D.degree i)) (Fin (D.degree i)) F) ∈ Ji :=
    hJi_top ▸ TwoSidedIdeal.mem_top _
  rw [TwoSidedIdeal.mem_mk'] at h1
  exact h1

/-- Each `D.maxBlockIdeal i` is a maximal two-sided algebra ideal of `B`. -/
theorem isMaximalAlgebraIdeal_maxBlockIdeal {B : Type*} [NonUnitalRing B] [Module F B]
    [IsScalarTower F B B] [SMulCommClass F B B]
    (D : FiniteAlgQuotData F B) (i : Fin D.blockCount) :
    IsMaximalAlgebraIdeal (D.maxBlockIdeal i) := by
  classical
  refine ⟨?_, fun I hlt ↦ ?_⟩
  · intro htop
    have hmem : D.blockIdem i ∈ D.maxBlockIdeal i := htop ▸ AlgebraIdeal.mem_top
    rw [mem_maxBlockIdeal_iff, D.quotHom_blockIdem i, Pi.single_eq_same] at hmem
    exact one_ne_zero hmem
  · have hnot : ¬ (I ≤ D.maxBlockIdeal i) := fun hle ↦ lt_irrefl _ (lt_of_lt_of_le hlt hle)
    obtain ⟨y, hyI, hy1⟩ := exists_quotHom_entry_eq_one D i hnot
    ext b
    simp only [AlgebraIdeal.mem_top, iff_true]
    have hsub : b - y * b ∈ D.maxBlockIdeal i := by
      rw [mem_maxBlockIdeal_iff]
      simp [hy1]
    have hb_eq : b = (b - y * b) + y * b := by abel
    rw [hb_eq]
    exact I.add_mem (hlt.le hsub) (I.mul_mem_right b hyI)

private def nonUnitalGeomSum {B : Type*} [NonUnitalRing B] (e r : B) : ℕ → B
  | 0 => e
  | m + 1 => nonUnitalGeomSum e r m + nonUnitalPow r m

private lemma nonUnitalGeomSum_spec {B : Type*} [NonUnitalRing B] {e r : B}
    (he : e * e = e) (her : e * r = r) (hre : r * e = r) :
    ∀ m : ℕ, (e - r) * nonUnitalGeomSum e r m = e - nonUnitalPow r m
  | 0 => by
    simp only [nonUnitalGeomSum, nonUnitalPow]
    calc (e - r) * e = e * e - r * e := sub_mul e r e
      _ = e - r := by rw [he, hre]
  | m + 1 => by
    have ih := nonUnitalGeomSum_spec he her hre m
    simp only [nonUnitalGeomSum]
    have hrpow : e * nonUnitalPow r m = nonUnitalPow r m := by
      induction m with
      | zero => exact her
      | succ k _ =>
        change e * (r * nonUnitalPow r k) = r * nonUnitalPow r k
        rw [← mul_assoc, her]
    calc (e - r) * (nonUnitalGeomSum e r m + nonUnitalPow r m)
      _ = (e - r) * nonUnitalGeomSum e r m + (e - r) * nonUnitalPow r m := mul_add _ _ _
      _ = (e - nonUnitalPow r m) +
          (e * nonUnitalPow r m - r * nonUnitalPow r m) := by
          rw [ih, sub_mul]
      _ = (e - nonUnitalPow r m) +
          (nonUnitalPow r m - nonUnitalPow r (m + 1)) := by
          rw [hrpow]; rfl
      _ = e - nonUnitalPow r (m + 1) := by abel

/-- For every algebra ideal `I` of a finite-dimensional algebra `B` and every Wedderburn block
index `i`, either `D.blockIdeal i ≤ I` or `I ≤ D.maxBlockIdeal i`. -/
theorem blockIdeal_le_or_le_maxBlockIdeal {B : Type*} [NonUnitalRing B] [Module F B]
    [IsScalarTower F B B] [SMulCommClass F B B] [FiniteDimensional F B]
    (D : FiniteAlgQuotData F B) (I : AlgebraIdeal F B) (i : Fin D.blockCount) :
    D.blockIdeal i ≤ I ∨ I ≤ D.maxBlockIdeal i := by
  classical
  by_cases hle : I ≤ D.maxBlockIdeal i
  · exact Or.inr hle
  · left
    obtain ⟨y, hyI, hy1⟩ := exists_quotHom_entry_eq_one D i hle
    let e := D.blockIdem i
    have he : e * e = e := D.blockIdem_idem i
    let z := e * y * e
    have hzI : z ∈ I := I.mul_mem_right e (I.mul_mem_left e hyI)
    let r := e - z
    have her : e * r = r := by
      calc e * (e - e * y * e) = e * e - (e * e) * y * e := by noncomm_ring
        _ = e - e * y * e := by rw [he]
    have hre : r * e = r := by
      calc (e - e * y * e) * e = e * e - e * y * (e * e) := by noncomm_ring
        _ = e - e * y * e := by rw [he]
    have hr_rad : r ∈ TauCeti.nonUnitalJacobson F B := by
      rw [← D.ker_quotHom]
      ext j
      by_cases hj : j = i
      · subst hj
        simp [r, z, e, D.quotHom_blockIdem j, hy1]
      · simp [r, z, e, D.quotHom_blockIdem i, hj]
    obtain ⟨k, _, hk0⟩ := exists_nonUnitalPow_eq_zero_of_mem_nonUnitalJacobson (F := F) B
    have he_eq : z * nonUnitalGeomSum e r k = e := by
      have hsub : e - r = z := sub_sub_self e z
      rw [← hsub, nonUnitalGeomSum_spec he her hre k, hk0 r hr_rad, sub_zero]
    have heI : e ∈ I := by
      rw [← he_eq]
      exact I.mul_mem_right _ hzI
    exact AlgebraIdeal.span_le.mpr (Set.singleton_subset_iff.mpr heI)

/-- If an algebra ideal `I` of `B` is not contained in `TauCeti.nonUnitalJacobson F B`, then `I`
contains `D.blockIdeal i` for some Wedderburn block `i`. -/
theorem exists_blockIdeal_le_of_not_le_jacobson {B : Type*} [NonUnitalRing B] [Module F B]
    [IsScalarTower F B B] [SMulCommClass F B B] [FiniteDimensional F B]
    (D : FiniteAlgQuotData F B) {I : AlgebraIdeal F B}
    (hnot : ¬ (I.toTwoSidedIdeal ≤ TauCeti.nonUnitalJacobson F B)) :
    ∃ i : Fin D.blockCount, D.blockIdeal i ≤ I := by
  have hex : ∃ x ∈ I, x ∉ TauCeti.nonUnitalJacobson F B := by
    by_contra h
    push Not at h
    exact hnot fun x hx ↦ h x hx
  obtain ⟨x, hxI, hxrad⟩ := hex
  rw [← D.ker_quotHom] at hxrad
  have hex_i : ∃ i : Fin D.blockCount, D.quotHom x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hxrad (funext h)
  obtain ⟨i, hxi⟩ := hex_i
  refine ⟨i, (blockIdeal_le_or_le_maxBlockIdeal D I i).resolve_right fun hle ↦ ?_⟩
  have hxm : x ∈ D.maxBlockIdeal i := hle hxI
  rw [mem_maxBlockIdeal_iff] at hxm
  exact hxi hxm

/-- Every proper algebra ideal of a finite-dimensional perfect subalgebra `B` is contained in
`D.maxBlockIdeal i` for some Wedderburn block `i`. -/
theorem exists_le_maxBlockIdeal_of_ne_top {A : Type*} [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A]
    {B : NonUnitalSubalgebra F A} [FiniteDimensional F B]
    (D : FiniteAlgQuotData F B) (hperf : IsPerfectAlgebra B)
    {I : AlgebraIdeal F B} (hI : I ≠ ⊤) :
    ∃ i : Fin D.blockCount, I ≤ D.maxBlockIdeal i := by
  obtain ⟨M, hMmax, hIM⟩ := AlgebraIdeal.exists_maximal_ge hI
  have hrad : TauCeti.nonUnitalJacobson F B ≤ M.toTwoSidedIdeal :=
    nonUnitalJacobson_le_maximal_of_isPerfect B hperf hMmax
  have hex_not : ∃ i : Fin D.blockCount, ¬ (D.blockIdeal i ≤ M) := by
    by_contra hall
    push Not at hall
    apply hMmax.1
    ext b
    simp only [AlgebraIdeal.mem_top, iff_true]
    let s : B := ∑ i : Fin D.blockCount, D.blockIdem i
    have hsM : s ∈ M := by
      refine sum_mem fun i _ ↦ ?_
      exact hall i (AlgebraIdeal.subset_span (Set.mem_singleton _))
    have hquots : D.quotHom s = 1 := by
      simp only [s, map_sum, D.quotHom_blockIdem]
      funext j
      simp
    have hdiff : b - s * b ∈ TauCeti.nonUnitalJacobson F B := by
      rw [← D.ker_quotHom, map_sub, map_mul, hquots, one_mul, sub_self]
    have hb_eq : b = (b - s * b) + s * b := by abel
    rw [hb_eq]
    exact M.add_mem (hrad hdiff) (M.mul_mem_right b hsM)
  obtain ⟨i, hi⟩ := hex_not
  exact ⟨i, hIM.trans ((blockIdeal_le_or_le_maxBlockIdeal D M i).resolve_left hi)⟩

/-- Every maximal algebra ideal of a finite-dimensional perfect subalgebra `B` equals
`D.maxBlockIdeal i` for some Wedderburn block `i`. -/
theorem eq_maxBlockIdeal_of_isMaximal {A : Type*} [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A]
    {B : NonUnitalSubalgebra F A} [FiniteDimensional F B]
    (D : FiniteAlgQuotData F B) (hperf : IsPerfectAlgebra B)
    {M : AlgebraIdeal F B} (hM : IsMaximalAlgebraIdeal M) :
    ∃ i : Fin D.blockCount, M = D.maxBlockIdeal i := by
  obtain ⟨i, hle⟩ := exists_le_maxBlockIdeal_of_ne_top D hperf hM.1
  refine ⟨i, le_antisymm hle ?_⟩
  by_contra hnot
  have hlt : M < D.maxBlockIdeal i := lt_of_le_of_ne hle fun heq ↦ hnot (heq ▸ le_rfl)
  exact (isMaximalAlgebraIdeal_maxBlockIdeal D i).1 (hM.2 _ hlt)

/-- If `A₀ ≤ A₁` are finite-dimensional perfect subalgebras of `A` and `Nontrivial A₀`, then there
exists a maximal algebra ideal `M` of `A₁` such that `A₀` is not contained in `M`. -/
theorem exists_maximal_avoiding_subalgebra {A : Type*} [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] [IsAlgClosed F]
    {A₀ A₁ : NonUnitalSubalgebra F A} [FiniteDimensional F A₀] [FiniteDimensional F A₁]
    [Nontrivial A₀] (hle : A₀ ≤ A₁) (hperf₀ : IsPerfectAlgebra A₀) :
    ∃ M : AlgebraIdeal F A₁, IsMaximalAlgebraIdeal M ∧
      ¬ ((A₀ : Set A) ⊆ Subtype.val '' (M : Set A₁)) := by
  let D₀ := finiteAlgQuotData (F := F) A₀
  let D₁ := finiteAlgQuotData (F := F) A₁
  have hrad₀ : TauCeti.nonUnitalJacobson F A₀ ≠ ⊤ :=
    nonUnitalJacobson_ne_top_of_isPerfectAlgebra A₀ hperf₀
  have hpos₀ : 0 < D₀.blockCount := by
    by_contra h0
    rw [Nat.not_lt, Nat.le_zero] at h0
    apply hrad₀
    ext x
    simp only [TwoSidedIdeal.mem_top, iff_true]
    rw [← D₀.ker_quotHom]
    ext i
    exact Fin.elim0 (h0 ▸ i)
  let i₀ : Fin D₀.blockCount := ⟨0, hpos₀⟩
  let e₀ : A₁ := ⟨(D₀.blockIdem i₀ : A), hle (D₀.blockIdem i₀).2⟩
  have he₀_idem : e₀ * e₀ = e₀ := by
    have hval : ((D₀.blockIdem i₀ : A₀) : A) * ((D₀.blockIdem i₀ : A₀) : A) =
        ((D₀.blockIdem i₀ : A₀) : A) :=
      congrArg (Subtype.val : A₀ → A) (D₀.blockIdem_idem i₀)
    exact Subtype.ext hval
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have hval : ((D₀.blockIdem i₀ : A₀) : A) = 0 := congrArg (Subtype.val : A₁ → A) h0
    have h0' : D₀.blockIdem i₀ = 0 := Subtype.ext hval
    have h1 : D₀.quotHom (D₀.blockIdem i₀) i₀ = 0 := by rw [h0', map_zero, Pi.zero_apply]
    rw [D₀.quotHom_blockIdem i₀, Pi.single_eq_same] at h1
    exact one_ne_zero h1
  have he₀_not_rad : e₀ ∉ TauCeti.nonUnitalJacobson F A₁ := by
    intro hmem
    obtain ⟨k, _, hk0⟩ := exists_nonUnitalPow_eq_zero_of_mem_nonUnitalJacobson (F := F) A₁
    have hpow : ∀ n : ℕ, nonUnitalPow e₀ n = e₀ := by
      intro n
      induction n with
      | zero => rfl
      | succ m ih =>
        change e₀ * nonUnitalPow e₀ m = e₀
        rw [ih, he₀_idem]
    exact he₀_ne (hpow k ▸ hk0 e₀ hmem)
  let I : AlgebraIdeal F A₁ := AlgebraIdeal.span {e₀}
  have hnot_rad : ¬ (I.toTwoSidedIdeal ≤ TauCeti.nonUnitalJacobson F A₁) := by
    intro hle_rad
    exact he₀_not_rad (hle_rad (AlgebraIdeal.subset_span (Set.mem_singleton e₀)))
  obtain ⟨j₁, hj₁⟩ := exists_blockIdeal_le_of_not_le_jacobson D₁ hnot_rad
  refine ⟨D₁.maxBlockIdeal j₁, isMaximalAlgebraIdeal_maxBlockIdeal D₁ j₁, fun hsub ↦ ?_⟩
  obtain ⟨m, hmM, hmeq⟩ := hsub (D₀.blockIdem i₀).2
  have he₀M : e₀ ∈ D₁.maxBlockIdeal j₁ := by
    have : m = e₀ := Subtype.ext hmeq
    rwa [← this]
  have hIM : I ≤ D₁.maxBlockIdeal j₁ :=
    AlgebraIdeal.span_le.mpr (Set.singleton_subset_iff.mpr he₀M)
  have hIdemM : D₁.blockIdem j₁ ∈ D₁.maxBlockIdeal j₁ :=
    (hj₁.trans hIM) (AlgebraIdeal.subset_span (Set.mem_singleton _))
  rw [mem_maxBlockIdeal_iff, D₁.quotHom_blockIdem j₁, Pi.single_eq_same] at hIdemM
  exact one_ne_zero hIdemM

end BlockIdeals

section RankUniqueness

variable {F : Type*} [Field F]
variable {A : Type*} [NonUnitalRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]

/-- By uniqueness of Wedderburn–Artin blocks, `algebraRank B` equals the infimum of the
Wedderburn block degrees `D.degree i`. -/
theorem algebraRank_eq_sInf_degree (B : NonUnitalSubalgebra F A)
    (D : FiniteAlgQuotData F B) :
    algebraRank B = sInf (Set.range D.degree) := by
  classical
  rw [algebraRank_def]
  dsimp only
  congr 1
  refine Set.ext fun d ↦ ?_
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨n, deg, instDeg, ⟨g⟩, j, rfl⟩
    have hne1 : ∀ i : Fin D.blockCount, Nonempty (Fin (D.degree i)) := fun i ↦
      Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (NeZero.ne (D.degree i)))
    have hne2 : ∀ k : Fin n, Nonempty (Fin (deg k)) := fun k ↦
      Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (NeZero.ne (deg k)))
    obtain ⟨σ, hσ⟩ :=
      @RingEquiv.wedderburn_blocks_unique _ _ _ (Fin D.blockCount) (Fin n)
        (fun _ ↦ F) (fun _ ↦ F) _ _
        (fun i ↦ Fin (D.degree i)) (fun k ↦ Fin (deg k)) _ _ hne1 hne2
        D.ringConQuotEquiv g
    refine ⟨σ.symm j, ?_⟩
    have hcard := (hσ (σ.symm j)).1
    simp only [Fintype.card_fin, Equiv.apply_symm_apply] at hcard
    exact hcard
  · rintro ⟨i, rfl⟩
    exact ⟨D.blockCount, D.degree, D.instNeZero, ⟨D.ringConQuotEquiv⟩, i, rfl⟩

/-- When `B ⧸ rad B` has at least one block, `algebraRank B` is achieved as `D.degree i` for
some Wedderburn block `i`. -/
theorem exists_degree_eq_algebraRank (B : NonUnitalSubalgebra F A)
    (D : FiniteAlgQuotData F B) [hne : Nonempty (Fin D.blockCount)] :
    ∃ i : Fin D.blockCount, D.degree i = algebraRank B := by
  rw [algebraRank_eq_sInf_degree B D]
  obtain ⟨i₀⟩ := hne
  exact Nat.sInf_mem ⟨D.degree i₀, Set.mem_range_self i₀⟩

/-- Every Wedderburn block degree `D.degree i` is at least `algebraRank B`. -/
theorem algebraRank_le_degree (B : NonUnitalSubalgebra F A)
    (D : FiniteAlgQuotData F B) (i : Fin D.blockCount) :
    algebraRank B ≤ D.degree i := by
  rw [algebraRank_eq_sInf_degree B D]
  exact Nat.sInf_le ⟨i, rfl⟩

/-- When `B ⧸ rad B` has at least one block, `1 ≤ algebraRank B`. -/
theorem one_le_algebraRank_of_nonempty (B : NonUnitalSubalgebra F A)
    (D : FiniteAlgQuotData F B) [Nonempty (Fin D.blockCount)] :
    1 ≤ algebraRank B := by
  obtain ⟨i, hi⟩ := exists_degree_eq_algebraRank B D
  rw [← hi]
  exact Nat.pos_of_ne_zero (NeZero.ne (D.degree i))

/-- For a finite-dimensional simple non-unital `F`-algebra `B` with `B ^ 2 = B`,
`Module.finrank F B = (algebraRank B) ^ 2`. -/
theorem finrank_eq_sq_algebraRank_of_isSimpleRing [IsAlgClosed F] (B : NonUnitalSubalgebra F A)
    [FiniteDimensional F B] (hsimp : IsSimpleRing B) (hperf : IsPerfectAlgebra B) :
    Module.finrank F B = (algebraRank B) ^ 2 := by
  classical
  let D := finiteAlgQuotData (F := F) B
  have hrad_bot : TauCeti.nonUnitalJacobson F B = ⊥ :=
    (eq_bot_or_eq_top (TauCeti.nonUnitalJacobson F B)).resolve_right
      (nonUnitalJacobson_ne_top_of_isPerfectAlgebra B hperf)
  have hquot_inj : Function.Injective D.quotHom := by
    intro a b hab
    rw [← sub_eq_zero, ← map_sub, D.ker_quotHom, hrad_bot, TwoSidedIdeal.mem_bot] at hab
    exact sub_eq_zero.mp hab
  have hnt : Nontrivial B := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    obtain ⟨I, J, hIJ⟩ := hsimp.simple.toNontrivial
    exact hIJ (TwoSidedIdeal.ext fun x ↦ by simp [Subsingleton.elim x 0])
  have hpos : 0 < D.blockCount := by
    by_contra h0
    rw [Nat.not_lt, Nat.le_zero] at h0
    obtain ⟨x, y, hxy⟩ := exists_pair_ne B
    apply hxy
    apply hquot_inj
    ext i
    exact Fin.elim0 (h0 ▸ i)
  have hle1 : D.blockCount ≤ 1 := by
    by_contra hgt
    rw [Nat.not_le] at hgt
    let i₀ : Fin D.blockCount := ⟨0, by omega⟩
    let i₁ : Fin D.blockCount := ⟨1, by omega⟩
    have hmax := isMaximalAlgebraIdeal_maxBlockIdeal D i₀
    have hbot : (D.maxBlockIdeal i₀).toTwoSidedIdeal = ⊥ :=
      (eq_bot_or_eq_top (D.maxBlockIdeal i₀).toTwoSidedIdeal).resolve_right fun htop ↦
        hmax.1 (AlgebraIdeal.ext fun b ↦ by
          simp only [AlgebraIdeal.mem_top, iff_true]
          rw [← AlgebraIdeal.mem_toTwoSidedIdeal, htop]
          trivial)
    have hmem : D.blockIdem i₁ ∈ D.maxBlockIdeal i₀ := by
      rw [mem_maxBlockIdeal_iff, D.quotHom_blockIdem i₁, Pi.single_eq_of_ne]
      intro h
      have : (0 : ℕ) = 1 := congrArg Fin.val h
      omega
    rw [← AlgebraIdeal.mem_toTwoSidedIdeal, hbot, TwoSidedIdeal.mem_bot] at hmem
    have h1 : D.quotHom (D.blockIdem i₁) i₁ = 0 := by rw [hmem, map_zero, Pi.zero_apply]
    rw [D.quotHom_blockIdem i₁, Pi.single_eq_same] at h1
    exact one_ne_zero h1
  let i₀ : Fin D.blockCount := ⟨0, hpos⟩
  have hsub : Subsingleton (Fin D.blockCount) :=
    ⟨fun a b ↦ Fin.ext (by omega)⟩
  have hne_fin : Nonempty (Fin D.blockCount) := ⟨i₀⟩
  have hrank : algebraRank B = D.degree i₀ := by
    obtain ⟨i, hi⟩ := exists_degree_eq_algebraRank B D
    rw [Subsingleton.elim i i₀] at hi
    exact hi.symm
  let linEquiv : B ≃ₗ[F] Matrix (Fin (D.degree i₀)) (Fin (D.degree i₀)) F :=
    LinearEquiv.ofBijective
      { toFun := fun b ↦ D.quotHom b i₀
        map_add' := fun a b ↦ by simp
        map_smul' := fun c a ↦ by simp }
      ⟨fun a b hab ↦ hquot_inj (funext fun j ↦ Subsingleton.elim j i₀ ▸ hab),
       fun M ↦ by
         obtain ⟨b, hb⟩ := D.quotHom_surjective (Pi.single i₀ M)
         exact ⟨b, by change D.quotHom b i₀ = M; rw [hb, Pi.single_eq_same]⟩⟩
  rw [linEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin,
    Module.finrank_self, mul_one, hrank, sq]

end RankUniqueness

section MatrixUnitLift

variable {F : Type*} [Field F]

private lemma exists_idempotent_lift_of_nilpotent_step {R : Type*} [Ring R] (y : R) :
    let n := y * y - y
    let y' := y + (1 - y - y) * n
    let c := (1 - y - y) * (1 - y - y) - (1 + 1 + 1 + 1)
    y' * y' - y' = n * (n * c) ∧ c * n = n * c := by
  intro n y' c
  have hyn : y * n = n * y := by
    dsimp only [n]
    noncomm_ring
  refine ⟨?_, ?_⟩
  · dsimp only [y', c, n]
    noncomm_ring
  · dsimp only [c, n]
    noncomm_ring

private lemma exists_idempotent_lift_of_nilpotent_pow {R S : Type*} [Ring R] [Ring S]
    (φ : R →+* S) :
    ∀ (m : ℕ) (y : R), φ (y * y - y) = 0 → (y * y - y) ^ (m + 1) = 0 →
      ∃ v : R, v * v = v ∧ φ v = φ y ∧
        (∀ u : R, u * y = y → u * v = v) ∧
        (∀ u : R, y * u = y → v * u = v)
  | 0, y, _, hpow => by
    rw [pow_one, sub_eq_zero] at hpow
    exact ⟨y, hpow, rfl, fun _ h ↦ h, fun _ h ↦ h⟩
  | m + 1, y, hφn, hpow => by
    let n := y * y - y
    let y' := y + (1 - y - y) * n
    let c := (1 - y - y) * (1 - y - y) - (1 + 1 + 1 + 1)
    obtain ⟨hy'eq, hcn⟩ := exists_idempotent_lift_of_nilpotent_step y
    have hφy' : φ y' = φ y := by
      dsimp only [y', n]
      rw [map_add, map_mul, hφn, mul_zero, add_zero]
    have hφn' : φ (y' * y' - y') = 0 := by
      rw [hy'eq, map_mul, hφn, zero_mul]
    have hcomm_nc : Commute n c := hcn.symm
    have hpow' : (y' * y' - y') ^ (m + 1) = 0 := by
      rw [hy'eq, ((Commute.refl n).mul_right hcomm_nc).mul_pow, Commute.mul_pow hcomm_nc,
        ← mul_assoc, ← pow_add]
      have hexp : m + 1 + (m + 1) = (m + 2) + m := by omega
      rw [hexp, pow_add, hpow, zero_mul, zero_mul]
    obtain ⟨v, hv_idem, hv_φ, hv_left, hv_right⟩ :=
      exists_idempotent_lift_of_nilpotent_pow φ m y' hφn' hpow'
    have hy'_factor : ∃ q : R, y' = y * q ∧ y' = q * y := by
      refine ⟨1 + (1 - y - y) * (y - 1), ?_, ?_⟩ <;>
        (dsimp only [y', n]; noncomm_ring)
    obtain ⟨q, hq_left, hq_right⟩ := hy'_factor
    refine ⟨v, hv_idem, hv_φ.trans hφy', fun u hu ↦ hv_left u ?_, fun u hu ↦ hv_right u ?_⟩
    · rw [hq_left, ← mul_assoc, hu]
    · rw [hq_right, mul_assoc, hu]

private lemma exists_ortho_idempotents_aux {R : Type*} [Ring R] {d : ℕ}
    (φ : R →+* Matrix (Fin d) (Fin d) F) (hφ_surj : Function.Surjective φ)
    (N : ℕ) (hN : ∀ z : R, φ z = 0 → z ^ (N + 1) = 0) :
    ∀ (k : ℕ) (hk : k ≤ d),
      ∃ f : Fin k → R,
        (∀ r : Fin k, f r * f r = f r) ∧
        (∀ r s : Fin k, r ≠ s → f r * f s = 0) ∧
        (∀ r : Fin k, φ (f r) = Matrix.single ⟨r.1, by omega⟩ ⟨r.1, by omega⟩ 1)
  | 0, _ => ⟨Fin.elim0, fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r⟩
  | k + 1, hk => by
    classical
    obtain ⟨f, hf_idem, hf_orth, hf_φ⟩ := exists_ortho_idempotents_aux φ hφ_surj N hN k (by omega)
    let s : R := ∑ r : Fin k, f r
    have hs_mul_left : ∀ r : Fin k, s * f r = f r := by
      intro r
      simp only [s, Finset.sum_mul]
      rw [Finset.sum_eq_single r]
      · exact hf_idem r
      · intro r' _ hne
        exact hf_orth r' r hne
      · intro hnot
        exact absurd (Finset.mem_univ r) hnot
    have hs_mul_right : ∀ r : Fin k, f r * s = f r := by
      intro r
      simp only [s, Finset.mul_sum]
      rw [Finset.sum_eq_single r]
      · exact hf_idem r
      · intro r' _ hne
        exact hf_orth r r' hne.symm
      · intro hnot
        exact absurd (Finset.mem_univ r) hnot
    have hs_idem : s * s = s := by
      calc s * s = ∑ r : Fin k, s * f r := by simp only [s, Finset.mul_sum]
        _ = ∑ r : Fin k, f r := Finset.sum_congr rfl fun r _ ↦ hs_mul_left r
    let u : R := 1 - s
    have hu_idem : u * u = u := by
      calc (1 - s) * (1 - s) = 1 - s - s + s * s := by noncomm_ring
        _ = 1 - s := by rw [hs_idem]; abel
    have hu_left : ∀ r : Fin k, u * f r = 0 := fun r ↦ by
      calc (1 - s) * f r = f r - s * f r := by noncomm_ring
        _ = 0 := by rw [hs_mul_left r, sub_self]
    have hu_right : ∀ r : Fin k, f r * u = 0 := fun r ↦ by
      calc f r * (1 - s) = f r - f r * s := by noncomm_ring
        _ = 0 := by rw [hs_mul_right r, sub_self]
    let pk : Fin d := ⟨k, by omega⟩
    let Ek : Matrix (Fin d) (Fin d) F := Matrix.single pk pk 1
    have hφu_Ek : φ u * Ek * φ u = Ek := by
      have hφs : φ s = ∑ r : Fin k, Matrix.single ⟨r.1, by omega⟩ ⟨r.1, by omega⟩ 1 := by
        simp only [s, map_sum, hf_φ]
      have h1 : φ s * Ek = 0 := by
        rw [hφs, Finset.sum_mul]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        apply Matrix.single_mul_single_of_ne
        intro h
        have : r.1 = k := congrArg Fin.val h
        omega
      have h2 : Ek * φ s = 0 := by
        rw [hφs, Finset.mul_sum]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        apply Matrix.single_mul_single_of_ne
        intro h
        have : k = r.1 := congrArg Fin.val h
        omega
      have hφu : φ u = 1 - φ s := by simp [u]
      calc φ u * Ek * φ u = (1 - φ s) * Ek * (1 - φ s) := by rw [hφu]
        _ = Ek - φ s * Ek - Ek * φ s + φ s * (Ek * φ s) := by noncomm_ring
        _ = Ek := by rw [h1, h2]; simp
    obtain ⟨a, ha⟩ := hφ_surj Ek
    let y : R := u * a * u
    have huy : u * y = y := by
      calc u * (u * a * u) = (u * u) * a * u := by simp only [mul_assoc]
        _ = y := by rw [hu_idem]
    have hyu : y * u = y := by
      calc (u * a * u) * u = u * a * (u * u) := by simp only [mul_assoc]
        _ = y := by rw [hu_idem]
    have hφy : φ y = Ek := by
      simp only [y, map_mul, ha, hφu_Ek]
    have hφn : φ (y * y - y) = 0 := by
      rw [map_sub, map_mul, hφy]
      simp [Ek]
    obtain ⟨ek, hek_idem, hek_φ, hek_left, hek_right⟩ :=
      exists_idempotent_lift_of_nilpotent_pow φ N y hφn (hN _ hφn)
    have huek : u * ek = ek := hek_left u huy
    have heku : ek * u = ek := hek_right u hyu
    refine ⟨Fin.snoc f ek, ?_, ?_, ?_⟩
    · intro r
      refine Fin.lastCases ?_ ?_ r
      · simpa using hek_idem
      · intro r'
        simpa using hf_idem r'
    · intro r r'
      refine Fin.lastCases ?_ ?_ r
      · refine Fin.lastCases ?_ ?_ r'
        · intro hne
          exact absurd rfl hne
        · intro j _
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          calc ek * f j = (ek * u) * f j := by rw [heku]
            _ = ek * (u * f j) := mul_assoc _ _ _
            _ = 0 := by rw [hu_left j, mul_zero]
      · intro i
        refine Fin.lastCases ?_ ?_ r'
        · intro _
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          calc f i * ek = f i * (u * ek) := by rw [huek]
            _ = (f i * u) * ek := (mul_assoc _ _ _).symm
            _ = 0 := by rw [hu_right i, zero_mul]
        · intro j hne
          have hij : i ≠ j := fun h ↦ hne (congrArg Fin.castSucc h)
          simpa using hf_orth i j hij
    · intro r
      refine Fin.lastCases ?_ ?_ r
      · simpa [Ek, pk] using hek_φ.trans hφy
      · intro j
        simpa using hf_φ j

private lemma exists_matrix_units_in_ring {R : Type*} [Ring R] {d : ℕ} [NeZero d]
    (φ : R →+* Matrix (Fin d) (Fin d) F) (hφ_surj : Function.Surjective φ)
    (N : ℕ) (hN : ∀ z : R, φ z = 0 → z ^ (N + 1) = 0) :
    ∃ E : Fin d → Fin d → R,
      (∀ p q r s : Fin d, E p q * E r s = if q = r then E p s else 0) ∧
      (∀ p q : Fin d, φ (E p q) = Matrix.single p q 1) := by
  classical
  obtain ⟨e, he_idem, he_orth, he_φ⟩ := exists_ortho_idempotents_aux φ hφ_surj N hN d le_rfl
  let p₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  have hstep : ∀ p : Fin d, ∃ (xp yp : R),
      e p₀ * xp = xp ∧ xp * e p = xp ∧
      e p * yp = yp ∧ yp * e p₀ = yp ∧
      xp * yp = e p₀ ∧ yp * xp = e p ∧
      φ xp = Matrix.single p₀ p 1 ∧ φ yp = Matrix.single p p₀ 1 := by
    intro p
    obtain ⟨ap, hap⟩ := hφ_surj (Matrix.single p₀ p 1)
    obtain ⟨bp, hbp⟩ := hφ_surj (Matrix.single p p₀ 1)
    let xp : R := e p₀ * ap * e p
    let yp' : R := e p * bp * e p₀
    have hxp_l : e p₀ * xp = xp := by
      calc e p₀ * (e p₀ * ap * e p) = (e p₀ * e p₀) * ap * e p := by simp only [mul_assoc]
        _ = xp := by rw [he_idem p₀]
    have hxp_r : xp * e p = xp := by
      calc (e p₀ * ap * e p) * e p = e p₀ * ap * (e p * e p) := by simp only [mul_assoc]
        _ = xp := by rw [he_idem p]
    have hyp'_l : e p * yp' = yp' := by
      calc e p * (e p * bp * e p₀) = (e p * e p) * bp * e p₀ := by simp only [mul_assoc]
        _ = yp' := by rw [he_idem p]
    have hyp'_r : yp' * e p₀ = yp' := by
      calc (e p * bp * e p₀) * e p₀ = e p * bp * (e p₀ * e p₀) := by simp only [mul_assoc]
        _ = yp' := by rw [he_idem p₀]
    have hφxp : φ xp = Matrix.single p₀ p 1 := by
      simp only [xp, map_mul, he_φ, hap, Matrix.single_mul_single_same, mul_one]
    have hφyp' : φ yp' = Matrix.single p p₀ 1 := by
      simp only [yp', map_mul, he_φ, hbp, Matrix.single_mul_single_same, mul_one]
    let wp : R := xp * yp'
    have hwp_l : e p₀ * wp = wp := by
      calc e p₀ * (xp * yp') = (e p₀ * xp) * yp' := (mul_assoc _ _ _).symm
        _ = wp := by rw [hxp_l]
    have hwp_r : wp * e p₀ = wp := by
      calc (xp * yp') * e p₀ = xp * (yp' * e p₀) := mul_assoc _ _ _
        _ = wp := by rw [hyp'_r]
    let rp : R := e p₀ - wp
    have hrp_l : e p₀ * rp = rp := by
      calc e p₀ * (e p₀ - wp) = e p₀ * e p₀ - e p₀ * wp := mul_sub _ _ _
        _ = rp := by rw [he_idem p₀, hwp_l]
    have hrp_r : rp * e p₀ = rp := by
      calc (e p₀ - wp) * e p₀ = e p₀ * e p₀ - wp * e p₀ := sub_mul _ _ _
        _ = rp := by rw [he_idem p₀, hwp_r]
    have hφrp : φ rp = 0 := by
      simp only [rp, wp, map_sub, map_mul, he_φ, hφxp, hφyp',
        Matrix.single_mul_single_same, mul_one, sub_self]
    have hrp_pow : nonUnitalPow rp (N + 1) = 0 := by
      have hpow_eq : ∀ k : ℕ, nonUnitalPow rp k = rp ^ (k + 1) := by
        intro k
        induction k with
        | zero => simp [nonUnitalPow_zero]
        | succ m ih =>
          change rp * nonUnitalPow rp m = rp ^ (m + 2)
          rw [ih, ← pow_succ']
      rw [hpow_eq, pow_succ', hN rp hφrp, mul_zero]
    have hrk_mul : ∀ k : ℕ, nonUnitalPow rp k * e p₀ = nonUnitalPow rp k := by
      intro k
      induction k with
      | zero => exact hrp_r
      | succ j ih =>
        change (rp * nonUnitalPow rp j) * e p₀ = rp * nonUnitalPow rp j
        rw [mul_assoc, ih]
    let vp : R := nonUnitalGeomSum (e p₀) rp (N + 1)
    have hvp_mul : wp * vp = e p₀ := by
      have hsub : e p₀ - rp = wp := sub_sub_self (e p₀) wp
      rw [← hsub, nonUnitalGeomSum_spec (he_idem p₀) hrp_l hrp_r (N + 1), hrp_pow, sub_zero]
    have hvp_r : vp * e p₀ = vp := by
      have hmul : ∀ m : ℕ, nonUnitalGeomSum (e p₀) rp m * e p₀ = nonUnitalGeomSum (e p₀) rp m := by
        intro m
        induction m with
        | zero => exact he_idem p₀
        | succ k ih =>
          simp only [nonUnitalGeomSum, add_mul, ih, hrk_mul k]
      exact hmul (N + 1)
    have hφvp : φ vp = Matrix.single p₀ p₀ 1 := by
      have hφgeom : ∀ m : ℕ, φ (nonUnitalGeomSum (e p₀) rp m) = Matrix.single p₀ p₀ 1 := by
        intro m
        induction m with
        | zero => exact he_φ p₀
        | succ k ih =>
          simp only [nonUnitalGeomSum, map_add, ih]
          have hφrk : φ (nonUnitalPow rp k) = 0 := by
            induction k with
            | zero => exact hφrp
            | succ j _ =>
              change φ (rp * nonUnitalPow rp j) = 0
              rw [map_mul, hφrp, zero_mul]
          rw [hφrk, add_zero]
      exact hφgeom (N + 1)
    let yp : R := yp' * vp
    have hyp_l : e p * yp = yp := by
      calc e p * (yp' * vp) = (e p * yp') * vp := (mul_assoc _ _ _).symm
        _ = yp := by rw [hyp'_l]
    have hyp_r : yp * e p₀ = yp := by
      calc (yp' * vp) * e p₀ = yp' * (vp * e p₀) := mul_assoc _ _ _
        _ = yp := by rw [hvp_r]
    have hxpyp : xp * yp = e p₀ := by
      calc xp * (yp' * vp) = (xp * yp') * vp := (mul_assoc _ _ _).symm
        _ = wp * vp := rfl
        _ = e p₀ := hvp_mul
    have hφyp : φ yp = Matrix.single p p₀ 1 := by
      simp only [yp, map_mul, hφyp', hφvp, Matrix.single_mul_single_same, mul_one]
    let zp : R := e p - yp * xp
    have hypxp_idem : (yp * xp) * (yp * xp) = yp * xp := by
      calc (yp * xp) * (yp * xp) = yp * (xp * yp) * xp := by simp only [mul_assoc]
        _ = yp * e p₀ * xp := by rw [hxpyp]
        _ = yp * xp := by rw [hyp_r]
    have hzp_idem : zp * zp = zp := by
      have hl : e p * (yp * xp) = yp * xp := by
        calc e p * (yp * xp) = (e p * yp) * xp := (mul_assoc _ _ _).symm
          _ = yp * xp := by rw [hyp_l]
      have hr : (yp * xp) * e p = yp * xp := by
        calc (yp * xp) * e p = yp * (xp * e p) := mul_assoc _ _ _
          _ = yp * xp := by rw [hxp_r]
      calc (e p - yp * xp) * (e p - yp * xp)
        _ = e p * e p - e p * (yp * xp) - (yp * xp) * e p + (yp * xp) * (yp * xp) := by
            noncomm_ring
        _ = e p - yp * xp := by
            rw [he_idem p, hl, hr, hypxp_idem]
            abel
    have hφzp : φ zp = 0 := by
      simp only [zp, map_sub, map_mul, he_φ, hφyp, hφxp,
        Matrix.single_mul_single_same, mul_one, sub_self]
    have hzp_zero : zp = 0 := by
      have hpow_idem : ∀ k : ℕ, zp ^ (k + 1) = zp := by
        intro k
        induction k with
        | zero => exact pow_one zp
        | succ m ih =>
          rw [pow_succ, ih, hzp_idem]
      rw [← hpow_idem N, hN zp hφzp]
    have hypxp : yp * xp = e p := sub_eq_zero.mp hzp_zero |>.symm
    exact ⟨xp, yp, hxp_l, hxp_r, hyp_l, hyp_r, hxpyp, hypxp, hφxp, hφyp⟩
  choose x y hxl hxr hyl hyr hxy hyx hφx hφy using hstep
  refine ⟨fun p q ↦ y p * x q, fun p q r s ↦ ?_, fun p q ↦ ?_⟩
  · by_cases hqr : q = r
    · subst hqr
      simp only [↓reduceIte]
      calc (y p * x q) * (y q * x s) = y p * (x q * y q) * x s := by simp only [mul_assoc]
        _ = y p * e p₀ * x s := by rw [hxy q]
        _ = y p * x s := by rw [hyr p]
    · simp only [hqr, ↓reduceIte]
      have hxqyr : x q * y r = 0 := by
        calc x q * y r = (x q * e q) * (e r * y r) := by rw [hxr q, hyl r]
          _ = x q * (e q * e r) * y r := by simp only [mul_assoc]
          _ = 0 := by rw [he_orth q r hqr, mul_zero, zero_mul]
      calc (y p * x q) * (y r * x s) = y p * (x q * y r) * x s := by simp only [mul_assoc]
        _ = 0 := by rw [hxqyr, mul_zero, zero_mul]
  · simp only [map_mul, hφy p, hφx q, Matrix.single_mul_single_same, mul_one]

private def matrixUnitAlgHom {B : Type*} [NonUnitalRing B] [Module F B]
    [IsScalarTower F B B] [SMulCommClass F B B] {d : ℕ}
    (E : Fin d → Fin d → B)
    (hE_mul : ∀ p q r s : Fin d, E p q * E r s = if q = r then E p s else 0) :
    Matrix (Fin d) (Fin d) F →ₙₐ[F] B where
  toFun M := ∑ p : Fin d, ∑ q : Fin d, M p q • E p q
  map_zero' := by simp
  map_add' M₁ M₂ := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
    rfl
  map_mul' M₁ M₂ := by
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
    have hterm : ∀ p q r s : Fin d,
        (M₁ p q * M₂ r s) • (E p q * E r s) =
          if q = r then (M₁ p q * M₂ r s) • E p s else 0 := by
      intro p q r s
      rw [hE_mul p q r s]
      by_cases hqr : q = r
      · simp [hqr]
      · simp [hqr]
    have hsum_eq :
        (∑ p : Fin d, ∑ q : Fin d, ∑ r : Fin d, ∑ s : Fin d,
          (M₁ p q * M₂ r s) • (E p q * E r s)) =
        ∑ p : Fin d, ∑ q : Fin d, ∑ s : Fin d, (M₁ p q * M₂ q s) • E p s := by
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      calc (∑ r : Fin d, ∑ s : Fin d, (M₁ p q * M₂ r s) • (E p q * E r s))
        _ = ∑ r : Fin d, ∑ s : Fin d,
              (if q = r then (M₁ p q * M₂ r s) • E p s else 0) :=
            Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ hterm p q r s
        _ = ∑ r : Fin d,
              (if q = r then ∑ s : Fin d, (M₁ p q * M₂ r s) • E p s else 0) :=
            Finset.sum_congr rfl fun r _ ↦ by by_cases hqr : q = r <;> simp [hqr]
        _ = ∑ s : Fin d, (M₁ p q * M₂ q s) • E p s := by
            simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hswap : (∑ r : Fin d, ∑ s : Fin d, ∑ p : Fin d, ∑ q : Fin d,
          (M₁ p q * M₂ r s) • (E p q * E r s)) =
        ∑ p : Fin d, ∑ q : Fin d, ∑ r : Fin d, ∑ s : Fin d,
          (M₁ p q * M₂ r s) • (E p q * E r s) := by
      conv_lhs =>
        arg 2; ext r
        rw [Finset.sum_comm]
        arg 2; ext p
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
    refine (calc ∑ r : Fin d, ∑ s : Fin d, ∑ p : Fin d, ∑ q : Fin d,
          (M₁ p q * M₂ r s) • (E p q * E r s)
      _ = ∑ p : Fin d, ∑ q : Fin d, ∑ r : Fin d, ∑ s : Fin d,
          (M₁ p q * M₂ r s) • (E p q * E r s) := hswap
      _ = ∑ p : Fin d, ∑ q : Fin d, ∑ s : Fin d, (M₁ p q * M₂ q s) • E p s := hsum_eq
      _ = ∑ p : Fin d, ∑ s : Fin d, ∑ q : Fin d, (M₁ p q * M₂ q s) • E p s :=
          Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
      _ = ∑ p : Fin d, ∑ s : Fin d, (M₁ * M₂) p s • E p s :=
          Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun s _ ↦ by
            rw [Matrix.mul_apply, Finset.sum_smul]).symm

private lemma isSimpleRing_range_matrix {A : Type*} [NonUnitalRing A] [Module F A]
    {d : ℕ} [NeZero d]
    (ψA : Matrix (Fin d) (Fin d) F →ₙₐ[F] A) (hψA_inj : Function.Injective ψA) :
    IsSimpleRing (NonUnitalAlgHom.range ψA) := by
  let S := NonUnitalAlgHom.range ψA
  refine ⟨{ toNontrivial := ⟨⟨⊥, ⊤, fun hbot_top ↦ ?_⟩⟩, eq_bot_or_eq_top := fun I ↦ ?_ }⟩
  · have h1 : (⟨ψA 1, 1, rfl⟩ : S) ∈ (⊤ : TwoSidedIdeal S) := TwoSidedIdeal.mem_top _
    rw [← hbot_top, TwoSidedIdeal.mem_bot] at h1
    have h1val : ψA 1 = ψA 0 := (congrArg (Subtype.val : S → A) h1).trans (map_zero ψA).symm
    exact one_ne_zero (hψA_inj h1val)
  · let J : TwoSidedIdeal (Matrix (Fin d) (Fin d) F) :=
      TwoSidedIdeal.mk' {M | (⟨ψA M, M, rfl⟩ : S) ∈ I}
        (by
          rw [Set.mem_ofPred_eq]
          have h0 : (⟨ψA 0, 0, rfl⟩ : S) = 0 := Subtype.ext (map_zero ψA)
          rw [h0]
          exact I.zero_mem)
        (fun {M₁ M₂} h₁ h₂ ↦ by
          rw [Set.mem_ofPred_eq] at h₁ h₂ ⊢
          have ha : (⟨ψA (M₁ + M₂), M₁ + M₂, rfl⟩ : S) =
              ⟨ψA M₁, M₁, rfl⟩ + ⟨ψA M₂, M₂, rfl⟩ := Subtype.ext (map_add ψA M₁ M₂)
          rw [ha]
          exact I.add_mem h₁ h₂)
        (fun {M} h ↦ by
          rw [Set.mem_ofPred_eq] at h ⊢
          have hn : (⟨ψA (-M), -M, rfl⟩ : S) = -⟨ψA M, M, rfl⟩ := Subtype.ext (map_neg ψA M)
          rw [hn]
          exact I.neg_mem h)
        (fun {M₁ M₂} h₂ ↦ by
          rw [Set.mem_ofPred_eq] at h₂ ⊢
          have hm : (⟨ψA (M₁ * M₂), M₁ * M₂, rfl⟩ : S) =
              ⟨ψA M₁, M₁, rfl⟩ * ⟨ψA M₂, M₂, rfl⟩ := Subtype.ext (map_mul ψA M₁ M₂)
          rw [hm]
          exact I.mul_mem_left ⟨ψA M₁, M₁, rfl⟩ ⟨ψA M₂, M₂, rfl⟩ h₂)
        (fun {M₁ M₂} h₁ ↦ by
          rw [Set.mem_ofPred_eq] at h₁ ⊢
          have hm : (⟨ψA (M₁ * M₂), M₁ * M₂, rfl⟩ : S) =
              ⟨ψA M₁, M₁, rfl⟩ * ⟨ψA M₂, M₂, rfl⟩ := Subtype.ext (map_mul ψA M₁ M₂)
          rw [hm]
          exact I.mul_mem_right ⟨ψA M₁, M₁, rfl⟩ ⟨ψA M₂, M₂, rfl⟩ h₁)
    rcases eq_bot_or_eq_top J with hbot | htop
    · left
      ext ⟨_, M, rfl⟩
      simp only [TwoSidedIdeal.mem_bot]
      refine ⟨fun hM ↦ ?_, fun h0 ↦ h0 ▸ I.zero_mem⟩
      have hMJ : M ∈ J := by
        rw [TwoSidedIdeal.mem_mk']
        exact hM
      rw [hbot, TwoSidedIdeal.mem_bot] at hMJ
      apply Subtype.ext
      change ψA M = 0
      rw [hMJ, map_zero]
    · right
      ext ⟨_, M, rfl⟩
      simp only [TwoSidedIdeal.mem_top, iff_true]
      have hMJ : M ∈ J := by
        rw [htop]
        exact TwoSidedIdeal.mem_top (R := Matrix (Fin d) (Fin d) F)
      rw [TwoSidedIdeal.mem_mk'] at hMJ
      exact hMJ

private lemma isPerfectAlgebra_range_matrix {A : Type*} [NonUnitalRing A] [Module F A]
    {d : ℕ}
    (ψA : Matrix (Fin d) (Fin d) F →ₙₐ[F] A) :
    IsPerfectAlgebra (NonUnitalAlgHom.range ψA) := by
  let S := NonUnitalAlgHom.range ψA
  refine le_antisymm ?_ fun x hx ↦ ?_
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact S.mul_mem ha hb
  · rcases hx with ⟨M, rfl⟩
    change ψA M ∈ subalgMul S S
    have hmul : ψA (1 * M) = ψA 1 * ψA M := map_mul ψA 1 M
    rw [one_mul] at hmul
    rw [hmul]
    exact mul_mem_subalgMul ⟨1, rfl⟩ ⟨M, rfl⟩

/-- Every Wedderburn matrix block `M_{d_i}(F)` of a finite-dimensional subalgebra `B ≤ A` lifts to
a simple non-unital subalgebra `S ≤ B` with `IsSimpleRing S`, `IsPerfectAlgebra S`, and
`Module.finrank F S = (D.degree i) ^ 2`. -/
theorem exists_simple_subalgebra_of_block {A : Type*} [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A]
    (B : NonUnitalSubalgebra F A) [FiniteDimensional F B]
    (D : FiniteAlgQuotData F B) (i : Fin D.blockCount) :
    ∃ S : NonUnitalSubalgebra F A,
      S ≤ B ∧ IsSimpleRing S ∧ IsPerfectAlgebra S ∧
      FiniteDimensional F S ∧ Module.finrank F S = (D.degree i) ^ 2 := by
  classical
  let d := D.degree i
  have : NeZero d := D.instNeZero i
  let e := D.blockIdem i
  have he : IsIdempotentElem e := D.blockIdem_idem i
  let φ : he.Corner →+* Matrix (Fin d) (Fin d) F :=
    { toFun := fun x ↦ D.quotHom x.1 i
      map_one' := by
        change D.quotHom (1 : he.Corner).1 i = 1
        rw [IsIdempotentElem.Corner.val_one, D.quotHom_blockIdem i]
        exact Pi.single_eq_same i 1
      map_mul' := fun x z ↦ by
        change D.quotHom (x * z).1 i = D.quotHom x.1 i * D.quotHom z.1 i
        rw [IsIdempotentElem.Corner.val_mul, map_mul, Pi.mul_apply]
      map_zero' := by
        change D.quotHom (0 : he.Corner).1 i = 0
        rw [IsIdempotentElem.Corner.val_zero, map_zero, Pi.zero_apply]
      map_add' := fun x z ↦ by
        change D.quotHom (x + z).1 i = D.quotHom x.1 i + D.quotHom z.1 i
        rw [IsIdempotentElem.Corner.val_add, map_add, Pi.add_apply] }
  have hφ_surj : Function.Surjective φ := by
    intro M
    obtain ⟨b, hb⟩ := D.quotHom_surjective (Pi.single i M)
    refine ⟨he.compress b, ?_⟩
    change D.quotHom (he.compress b).1 i = M
    rw [he.val_compress, map_mul, map_mul, Pi.mul_apply, Pi.mul_apply, D.quotHom_blockIdem i,
      Pi.single_eq_same, hb, Pi.single_eq_same, one_mul, mul_one]
  obtain ⟨N, _, hN_B⟩ := exists_nonUnitalPow_eq_zero_of_mem_nonUnitalJacobson (F := F) B
  have hN_corner : ∀ z : he.Corner, φ z = 0 → z ^ (N + 1) = 0 := by
    intro z hφz
    have hz_rad : z.1 ∈ TauCeti.nonUnitalJacobson F B := by
      rw [← D.ker_quotHom]
      refine funext fun j ↦ ?_
      by_cases hj : j = i
      · subst hj
        exact hφz
      · have hleft : z.1 = e * z.1 := (he.mul_corner_val z).symm
        rw [hleft, map_mul, Pi.mul_apply, D.quotHom_blockIdem i,
          Pi.single_eq_of_ne hj, zero_mul, Pi.zero_apply]
    have hpow_val : ∀ k : ℕ, (z ^ (k + 1)).1 = nonUnitalPow z.1 k := by
      intro k
      induction k with
      | zero => simp [nonUnitalPow_zero]
      | succ m ih =>
        rw [pow_succ', IsIdempotentElem.Corner.val_mul, nonUnitalPow_succ]
        exact congrArg (z.1 * ·) ih
    apply Subtype.ext
    rw [IsIdempotentElem.Corner.val_zero, hpow_val N, hN_B z.1 hz_rad]
  obtain ⟨E, hE_mul, hE_φ⟩ := exists_matrix_units_in_ring φ hφ_surj N hN_corner
  let ψ : Matrix (Fin d) (Fin d) F →ₙₐ[F] B :=
    matrixUnitAlgHom (fun p q ↦ (E p q).1) fun p q r s ↦ by
      rw [← IsIdempotentElem.Corner.val_mul, hE_mul p q r s]
      by_cases hqr : q = r
      · simp [hqr]
      · simp [hqr]
  have hφψ : ∀ M : Matrix (Fin d) (Fin d) F, D.quotHom (ψ M) i = M := by
    intro M
    have hE_entry : ∀ p q : Fin d, D.quotHom (E p q).1 i = Matrix.single p q 1 := hE_φ
    change D.quotHom (∑ p : Fin d, ∑ q : Fin d, M p q • (E p q).1) i = M
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, hE_entry]
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro c₁ _ hc₁
        simp [hc₁]
      · intro hb
        exact absurd (Finset.mem_univ b) hb
    · intro c _ hc
      exact Finset.sum_eq_zero fun c₁ _ ↦ by simp [hc]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  have hψ_inj : Function.Injective ψ := by
    intro M₁ M₂ hM
    have h1 := congrArg (fun b : B ↦ D.quotHom b i) hM
    simpa [hφψ] using h1
  let valB : B →ₙₐ[F] A :=
    { toFun := Subtype.val
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let ψA : Matrix (Fin d) (Fin d) F →ₙₐ[F] A := valB.comp ψ
  have hψA_inj : Function.Injective ψA := Subtype.val_injective.comp hψ_inj
  let linHom : Matrix (Fin d) (Fin d) F →ₗ[F] NonUnitalAlgHom.range ψA :=
    { toFun := fun M ↦ ⟨ψA M, M, rfl⟩
      map_add' := fun M₁ M₂ ↦ Subtype.ext (map_add ψA M₁ M₂)
      map_smul' := fun c M ↦ Subtype.ext (map_smul ψA c M) }
  let linEquiv : Matrix (Fin d) (Fin d) F ≃ₗ[F] NonUnitalAlgHom.range ψA :=
    LinearEquiv.ofBijective linHom
      ⟨fun M₁ M₂ h ↦ hψA_inj (congrArg (Subtype.val : NonUnitalAlgHom.range ψA → A) h),
       fun ⟨_, M, rfl⟩ ↦ ⟨M, rfl⟩⟩
  refine ⟨NonUnitalAlgHom.range ψA, ?_,
    isSimpleRing_range_matrix ψA hψA_inj,
    isPerfectAlgebra_range_matrix ψA,
    LinearEquiv.finiteDimensional linEquiv, ?_⟩
  · rintro _ ⟨M, rfl⟩
    exact (ψ M).2
  · rw [← linEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin,
      Module.finrank_self, mul_one, sq]

end MatrixUnitLift

section PerfectCoreExtension

variable {F : Type*} [Field F] [IsAlgClosed F]
variable {A : Type*} [NonUnitalRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]

/-- Every maximal two-sided algebra ideal `M₀` of `perfectCore B` extends to a maximal two-sided
algebra ideal `M` of `B` (`M ∩ perfectCore B = M₀`). -/
theorem exists_maximal_comap_perfectCore (B : NonUnitalSubalgebra F A) [FiniteDimensional F B]
    {M₀ : AlgebraIdeal F (perfectCore B)} (hM₀ : IsMaximalAlgebraIdeal M₀) :
    ∃ M : AlgebraIdeal F B, IsMaximalAlgebraIdeal M ∧
      M.comap (NonUnitalSubalgebra.inclusion (subalgPow_one B ▸ perfectCore_le B le_rfl)) = M₀ := by
  classical
  let P := perfectCore B
  have hPB : P ≤ B := subalgPow_one B ▸ perfectCore_le B le_rfl
  obtain ⟨N, hN1, hstab, hPN⟩ := exists_perfectCore_eq_subalgPow B
  have hPB_mul : subalgMul P B ≤ P.toSubmodule := by
    have h1 : subalgMul (subalgPow B N) (subalgPow B 1) = (subalgPow B (N + 1)).toSubmodule :=
      subalgMul_subalgPow_eq B hN1 le_rfl
    rw [subalgPow_one, hstab (N + 1) (Nat.le_succ N), ← hPN] at h1
    exact h1.le
  have hBP_mul : subalgMul B P ≤ P.toSubmodule := by
    have h1 : subalgMul (subalgPow B 1) (subalgPow B N) = (subalgPow B (1 + N)).toSubmodule :=
      subalgMul_subalgPow_eq B le_rfl hN1
    rw [subalgPow_one, Nat.add_comm 1 N, hstab (N + 1) (Nat.le_succ N), ← hPN] at h1
    exact h1.le
  have hP_fin : FiniteDimensional F P :=
    FiniteDimensional.of_injective
      (Submodule.inclusion (show P.toSubmodule ≤ B.toSubmodule from hPB))
      (Submodule.inclusion_injective _)
  let incl : P →ₙₐ[F] B := NonUnitalSubalgebra.inclusion hPB
  let IB : AlgebraIdeal F B := AlgebraIdeal.span (incl '' (M₀ : Set P))
  let P_ideal : AlgebraIdeal F B :=
    { toTwoSidedIdeal := TwoSidedIdeal.mk' {b : B | (b : A) ∈ P}
        (by rw [Set.mem_ofPred_eq]; exact P.zero_mem)
        (fun {x y} hx hy ↦ by rw [Set.mem_ofPred_eq] at hx hy ⊢; exact P.add_mem hx hy)
        (fun {x} hx ↦ by rw [Set.mem_ofPred_eq] at hx ⊢; exact P.neg_mem hx)
        (fun {a x} hx ↦ by
          rw [Set.mem_ofPred_eq] at hx ⊢
          exact hBP_mul (mul_mem_subalgMul a.2 hx))
        (fun {x a} hx ↦ by
          rw [Set.mem_ofPred_eq] at hx ⊢
          exact hPB_mul (mul_mem_subalgMul hx a.2))
      smul_mem' := fun c {x} hx ↦ by
        rw [TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq] at hx ⊢
        exact P.smul_mem c hx }
  have hIB_le_P : ∀ b ∈ IB, (b : A) ∈ P := by
    intro b hb
    have hle : IB ≤ P_ideal := by
      refine AlgebraIdeal.span_le.mpr ?_
      rintro _ ⟨m, _, rfl⟩
      change incl m ∈ P_ideal.toTwoSidedIdeal
      rw [TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq]
      exact m.2
    have hbP : b ∈ P_ideal.toTwoSidedIdeal := hle hb
    rw [TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq] at hbP
    exact hbP
  have hP_IB_P : ∀ (p₁ : P) (b : B) (p₂ : P) (hb : b ∈ IB),
      (⟨(p₁ : A) * (b : A) * (p₂ : A),
        P.mul_mem (P.mul_mem p₁.2 (hIB_le_P b hb)) p₂.2⟩ : P) ∈ M₀ := by
    intro p₁ b p₂ hb
    let K : AlgebraIdeal F B :=
      { toTwoSidedIdeal := TwoSidedIdeal.mk'
          {x : B | ∀ (q₁ q₂ : P),
            ∃ hmem : (q₁ : A) * (x : A) * (q₂ : A) ∈ P,
              (⟨(q₁ : A) * (x : A) * (q₂ : A), hmem⟩ : P) ∈ M₀}
          (fun q₁ q₂ ↦ ⟨by simp, by
            have heq : (⟨(q₁ : A) * ((0 : B) : A) * (q₂ : A), by simp⟩ : P) = 0 :=
              Subtype.ext (by simp)
            rw [heq]
            exact M₀.zero_mem⟩)
          (fun {x y} hx hy q₁ q₂ ↦ by
            obtain ⟨hx1, hx2⟩ := hx q₁ q₂
            obtain ⟨hy1, hy2⟩ := hy q₁ q₂
            have hadd : (q₁ : A) * ((x + y : B) : A) * (q₂ : A) =
                ((q₁ : A) * (x : A) * (q₂ : A)) + ((q₁ : A) * (y : A) * (q₂ : A)) := by
              simp [mul_add, add_mul]
            refine ⟨hadd ▸ P.add_mem hx1 hy1, ?_⟩
            have heq : (⟨(q₁ : A) * ((x + y : B) : A) * (q₂ : A), hadd ▸ P.add_mem hx1 hy1⟩ : P) =
                ⟨(q₁ : A) * (x : A) * (q₂ : A), hx1⟩ + ⟨(q₁ : A) * (y : A) * (q₂ : A), hy1⟩ :=
              Subtype.ext hadd
            rw [heq]
            exact M₀.add_mem hx2 hy2)
          (fun {x} hx q₁ q₂ ↦ by
            obtain ⟨hx1, hx2⟩ := hx q₁ q₂
            have hneg : (q₁ : A) * ((-x : B) : A) * (q₂ : A) =
                -((q₁ : A) * (x : A) * (q₂ : A)) := by simp
            refine ⟨hneg ▸ P.neg_mem hx1, ?_⟩
            have heq : (⟨(q₁ : A) * ((-x : B) : A) * (q₂ : A), hneg ▸ P.neg_mem hx1⟩ : P) =
                -⟨(q₁ : A) * (x : A) * (q₂ : A), hx1⟩ :=
              Subtype.ext hneg
            rw [heq]
            exact M₀.neg_mem hx2)
          (fun {a x} hx q₁ q₂ ↦ by
            have hq₁a : (q₁ : A) * (a : A) ∈ P :=
              hPB_mul (mul_mem_subalgMul q₁.2 a.2)
            obtain ⟨hx1, hx2⟩ := hx ⟨(q₁ : A) * (a : A), hq₁a⟩ q₂
            have hassoc : (q₁ : A) * ((a * x : B) : A) * (q₂ : A) =
                ((q₁ : A) * (a : A)) * (x : A) * (q₂ : A) := by
              simp [mul_assoc]
            refine ⟨hassoc ▸ hx1, ?_⟩
            have heq : (⟨(q₁ : A) * ((a * x : B) : A) * (q₂ : A), hassoc ▸ hx1⟩ : P) =
                ⟨((q₁ : A) * (a : A)) * (x : A) * (q₂ : A), hx1⟩ :=
              Subtype.ext hassoc
            rw [heq]
            exact hx2)
          (fun {x a} hx q₁ q₂ ↦ by
            have haq₂ : (a : A) * (q₂ : A) ∈ P :=
              hBP_mul (mul_mem_subalgMul a.2 q₂.2)
            obtain ⟨hx1, hx2⟩ := hx q₁ ⟨(a : A) * (q₂ : A), haq₂⟩
            have hassoc : (q₁ : A) * ((x * a : B) : A) * (q₂ : A) =
                (q₁ : A) * (x : A) * ((a : A) * (q₂ : A)) := by
              simp [mul_assoc]
            refine ⟨hassoc ▸ hx1, ?_⟩
            have heq : (⟨(q₁ : A) * ((x * a : B) : A) * (q₂ : A), hassoc ▸ hx1⟩ : P) =
                ⟨(q₁ : A) * (x : A) * ((a : A) * (q₂ : A)), hx1⟩ :=
              Subtype.ext hassoc
            rw [heq]
            exact hx2)
        smul_mem' := fun c {x} hx ↦ by
          have hx' : ∀ r₁ r₂ : P,
              ∃ hmem : (r₁ : A) * (x : A) * (r₂ : A) ∈ P,
                (⟨(r₁ : A) * (x : A) * (r₂ : A), hmem⟩ : P) ∈ M₀ := by
            simpa using hx
          have hgoal : ∀ q₁ q₂ : P,
              ∃ hmem : (q₁ : A) * ((c • x : B) : A) * (q₂ : A) ∈ P,
                (⟨(q₁ : A) * ((c • x : B) : A) * (q₂ : A), hmem⟩ : P) ∈ M₀ := by
            intro q₁ q₂
            obtain ⟨hx1, hx2⟩ := hx' q₁ q₂
            have hsmul : (q₁ : A) * ((c • x : B) : A) * (q₂ : A) =
                c • ((q₁ : A) * (x : A) * (q₂ : A)) := by
              simp [smul_mul_assoc, mul_smul_comm]
            refine ⟨hsmul ▸ P.smul_mem c hx1, ?_⟩
            have heq : (⟨(q₁ : A) * ((c • x : B) : A) * (q₂ : A), hsmul ▸ P.smul_mem c hx1⟩ : P) =
                c • ⟨(q₁ : A) * (x : A) * (q₂ : A), hx1⟩ :=
              Subtype.ext hsmul
            rw [heq]
            exact M₀.smul_mem' c hx2
          simpa using hgoal }
    have hIB_K : IB ≤ K := by
      refine AlgebraIdeal.span_le.mpr ?_
      rintro _ ⟨m, hmM₀, rfl⟩
      change incl m ∈ K.toTwoSidedIdeal
      rw [TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq]
      intro q₁ q₂
      refine ⟨P.mul_mem (P.mul_mem q₁.2 m.2) q₂.2, ?_⟩
      have heq : (⟨(q₁ : A) * ((incl m : B) : A) * (q₂ : A),
          P.mul_mem (P.mul_mem q₁.2 m.2) q₂.2⟩ : P) = q₁ * m * q₂ :=
        Subtype.ext rfl
      rw [heq]
      exact M₀.mul_mem_right q₂ (M₀.mul_mem_left q₁ hmM₀)
    have hK : b ∈ K.toTwoSidedIdeal := hIB_K hb
    rw [TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq] at hK
    obtain ⟨_, hmem⟩ := hK p₁ p₂
    exact hmem
  have hcomap_IB : IB.comap incl = M₀ := by
    refine le_antisymm ?_ (fun m hm ↦ AlgebraIdeal.subset_span (Set.mem_image_of_mem incl hm))
    by_contra hnot
    have hlt : M₀ < IB.comap incl := lt_of_le_of_ne
      (fun m hm ↦ AlgebraIdeal.subset_span (Set.mem_image_of_mem incl hm))
      fun heq ↦ hnot (heq ▸ le_rfl)
    have htop : IB.comap incl = ⊤ := hM₀.2 _ hlt
    have hperfP : IsPerfectAlgebra P := isPerfectAlgebra_perfectCore B
    have hmul_in_P : ∀ {z : A}, z ∈ subalgMul P P → z ∈ P := by
      intro z hz
      rw [← NonUnitalSubalgebra.mem_toSubmodule, ← hperfP]
      exact hz
    have hP2 : ∀ w ∈ P, w ∈ subalgMul P P := by
      intro w hw
      rw [hperfP]
      exact hw
    apply hM₀.1
    ext p
    simp only [AlgebraIdeal.mem_top, iff_true]
    refine Submodule.span_induction
      (p := fun w hw ↦ (⟨w, hmul_in_P hw⟩ : P) ∈ M₀)
      ?_ ?_ ?_ ?_ (hP2 p.1 p.2)
    · rintro _ ⟨p₁, hp₁, y, hy, rfl⟩
      refine Submodule.span_induction
        (p := fun z hz ↦ (⟨p₁ * z, P.mul_mem hp₁ (hmul_in_P hz)⟩ : P) ∈ M₀)
        ?_ ?_ ?_ ?_ (hP2 y hy)
      · rintro _ ⟨x, hx, p₂, hp₂, rfl⟩
        have hx_ib : incl ⟨x, hx⟩ ∈ IB := by
          have hmem_top : (⟨x, hx⟩ : P) ∈ (⊤ : AlgebraIdeal F P) := AlgebraIdeal.mem_top
          rw [← htop] at hmem_top
          exact hmem_top
        have hres := hP_IB_P ⟨p₁, hp₁⟩ (incl ⟨x, hx⟩) ⟨p₂, hp₂⟩ hx_ib
        have heq : (⟨p₁ * (x * p₂), P.mul_mem hp₁ (hmul_in_P (mul_mem_subalgMul hx hp₂))⟩ : P) =
            ⟨p₁ * x * p₂, P.mul_mem (P.mul_mem hp₁ (hIB_le_P (incl ⟨x, hx⟩) hx_ib)) hp₂⟩ :=
          Subtype.ext (mul_assoc _ _ _).symm
        rw [heq]
        exact hres
      · have heq : (⟨p₁ * 0, P.mul_mem hp₁ (hmul_in_P (zero_mem _))⟩ : P) = 0 :=
          Subtype.ext (mul_zero _)
        rw [heq]
        exact M₀.zero_mem
      · intro u v hu hv ihu ihv
        have hadd : (⟨p₁ * (u + v), P.mul_mem hp₁ (hmul_in_P (add_mem hu hv))⟩ : P) =
            ⟨p₁ * u, P.mul_mem hp₁ (hmul_in_P hu)⟩ +
            ⟨p₁ * v, P.mul_mem hp₁ (hmul_in_P hv)⟩ := by
          ext; simp [mul_add]
        rw [hadd]
        exact M₀.add_mem ihu ihv
      · intro c u hu ihu
        have hsmul : (⟨p₁ * (c • u), P.mul_mem hp₁ (hmul_in_P (Submodule.smul_mem _ c hu))⟩ : P) =
            c • ⟨p₁ * u, P.mul_mem hp₁ (hmul_in_P hu)⟩ := by
          ext; simp [mul_smul_comm]
        rw [hsmul]
        exact M₀.smul_mem' c ihu
    · have heq : (⟨(0 : A), hmul_in_P (zero_mem _)⟩ : P) = 0 := Subtype.ext rfl
      rw [heq]
      exact M₀.zero_mem
    · intro u v hu hv ihu ihv
      have hadd : (⟨u + v, hmul_in_P (add_mem hu hv)⟩ : P) =
          ⟨u, hmul_in_P hu⟩ + ⟨v, hmul_in_P hv⟩ := by ext; rfl
      rw [hadd]
      exact M₀.add_mem ihu ihv
    · intro c u hu ihu
      have hsmul : (⟨c • u, hmul_in_P (Submodule.smul_mem _ c hu)⟩ : P) =
          c • ⟨u, hmul_in_P hu⟩ := by ext; rfl
      rw [hsmul]
      exact M₀.smul_mem' c ihu
  let DB := finiteAlgQuotData (F := F) B
  have hidem_in_P : ∀ j : Fin DB.blockCount, (DB.blockIdem j : A) ∈ P := by
    intro j
    dsimp only [P]
    rw [hPN]
    have hpow : ∀ m : ℕ, nonUnitalPow (DB.blockIdem j) m = DB.blockIdem j := by
      intro m
      induction m with
      | zero => rfl
      | succ k ih =>
        change DB.blockIdem j * nonUnitalPow (DB.blockIdem j) k = DB.blockIdem j
        rw [ih, DB.blockIdem_idem j]
    have hmem : (DB.blockIdem j : A) ∈ subalgPow B (N + 1) := by
      rw [← hpow N]
      have hpow_mem :
          ∀ m : ℕ, ((nonUnitalPow (DB.blockIdem j) m : B) : A) ∈ subalgPow B (m + 1) := by
        intro m
        induction m with
        | zero => exact (DB.blockIdem j).2
        | succ k ih =>
          rw [← NonUnitalSubalgebra.mem_toSubmodule, subalgPow_succ_toSubmodule B (by omega)]
          exact mul_mem_subalgMul (DB.blockIdem j).2 ih
      exact hpow_mem N
    exact subalgPow_antitone B (Nat.le_succ N) hmem
  have hex_j : ∃ j : Fin DB.blockCount,
      (⟨(DB.blockIdem j : A), hidem_in_P j⟩ : P) ∉ M₀ := by
    by_contra hall
    push Not at hall
    apply hM₀.1
    ext p
    simp only [AlgebraIdeal.mem_top, iff_true]
    let s : B := ∑ j : Fin DB.blockCount, DB.blockIdem j
    have hcoe_sum : ∀ {H : NonUnitalSubalgebra F A} (S : Finset (Fin DB.blockCount))
        (f : Fin DB.blockCount → H), ((∑ j ∈ S, f j : H) : A) = ∑ j ∈ S, (f j : A) := by
      intro H S f
      induction S using Finset.induction_on with
      | empty => simp
      | insert a T ha ih => simp [Finset.sum_insert ha, ih]
    have hs_in_P : (s : A) ∈ P := by
      dsimp only [s]
      rw [hcoe_sum]
      exact sum_mem fun j _ ↦ hidem_in_P j
    let sP : P := ⟨(s : A), hs_in_P⟩
    have hsP_M₀ : sP ∈ M₀ := by
      have heq : sP = ∑ j : Fin DB.blockCount, ⟨(DB.blockIdem j : A), hidem_in_P j⟩ := by
        ext
        dsimp only [sP, s]
        rw [hcoe_sum, hcoe_sum]
      rw [heq]
      exact sum_mem fun j _ ↦ hall j
    have hquots : DB.quotHom s = 1 := by
      simp only [s, map_sum, DB.quotHom_blockIdem]
      funext k
      simp
    have hdiff_B : incl p - s * incl p ∈ TauCeti.nonUnitalJacobson F B := by
      rw [← DB.ker_quotHom, map_sub, map_mul, hquots, one_mul, sub_self]
    have hdiff_P : p - sP * p ∈ TauCeti.nonUnitalJacobson F P := by
      have hmemP : ((p - sP * p : P) : A) ∈ P := (p - sP * p).2
      have hsub_eq : (⟨((p - sP * p : P) : A), hPB hmemP⟩ : B) = incl p - s * incl p :=
        Subtype.ext rfl
      have hres := nonUnitalJacobson_inf_le (F := F) hPB hmemP (hsub_eq ▸ hdiff_B)
      convert hres using 1
    have hrad_M₀ : TauCeti.nonUnitalJacobson F P ≤ M₀.toTwoSidedIdeal :=
      nonUnitalJacobson_le_maximal_of_isPerfect P (isPerfectAlgebra_perfectCore B) hM₀
    have hp_eq : p = (p - sP * p) + sP * p := by abel
    rw [hp_eq]
    exact M₀.add_mem (hrad_M₀ hdiff_P) (M₀.mul_mem_right p hsP_M₀)
  obtain ⟨j, hj⟩ := hex_j
  have hnot_le : ¬ (DB.blockIdeal j ≤ IB) := by
    intro hle
    have hidem_IB : DB.blockIdem j ∈ IB :=
      hle (AlgebraIdeal.subset_span (Set.mem_singleton _))
    have hmem_comap : (⟨(DB.blockIdem j : A), hidem_in_P j⟩ : P) ∈ IB.comap incl := hidem_IB
    rw [hcomap_IB] at hmem_comap
    exact hj hmem_comap
  have hIB_max : IB ≤ DB.maxBlockIdeal j :=
    (blockIdeal_le_or_le_maxBlockIdeal DB IB j).resolve_left hnot_le
  refine ⟨DB.maxBlockIdeal j, isMaximalAlgebraIdeal_maxBlockIdeal DB j, ?_⟩
  have hle_comap : M₀ ≤ (DB.maxBlockIdeal j).comap incl :=
    fun m hm ↦ hIB_max (AlgebraIdeal.subset_span ⟨m, hm, rfl⟩)
  refine le_antisymm ?_ hle_comap
  by_contra hnot_sub
  have hlt : M₀ < (DB.maxBlockIdeal j).comap incl :=
    lt_of_le_of_ne hle_comap fun heq ↦ hnot_sub (heq ▸ le_rfl)
  have htop : (DB.maxBlockIdeal j).comap incl = ⊤ := hM₀.2 _ hlt
  have hidem_top : (⟨(DB.blockIdem j : A), hidem_in_P j⟩ : P) ∈
      (DB.maxBlockIdeal j).comap incl := htop ▸ AlgebraIdeal.mem_top
  have hidem_eq : incl ⟨(DB.blockIdem j : A), hidem_in_P j⟩ = DB.blockIdem j := Subtype.ext rfl
  rw [AlgebraIdeal.mem_comap, hidem_eq, mem_maxBlockIdeal_iff, DB.quotHom_blockIdem j,
    Pi.single_eq_same] at hidem_top
  exact one_ne_zero hidem_top

end PerfectCoreExtension

end Papers.arxiv_2101_02276

