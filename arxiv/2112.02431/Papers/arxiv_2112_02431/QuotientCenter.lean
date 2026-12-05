module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oksana Bezushchak, Waldemar Hołubowski,
   Bogdana Oliynyk, "Ideals of general linear Lie algebras of infinite-dimensional vector
   spaces", arXiv:2112.02431v1, https://arxiv.org/abs/2112.02431v1. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import Papers.arxiv_2112_02431.AssociativeIdeals

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Projection
import Mathlib.Order.Zorn

/-!
# Primality and Center of Quotients of Endomorphism Rings by Rank-Bounded Ideals

For an infinite-dimensional left vector space `V` over a division ring `D` (respectively a field
`F`) and an infinite cardinal `ℵ₀ ≤ α ≤ Module.rank D V`, this module establishes:

- **Primality of rank-bounded ideals and their quotients**: the two-sided ideal
  `Module.End.rankLtIdeal D V α hα` is prime (`Module.End.isPrime_rankLtIdeal`), and hence the
  quotient ring `Module.End D V ⧸ Module.End.rankLtIdeal D V α hα` is a prime ring
  (`Module.End.isPrimeRing_quotient_rankLtIdeal`).
- **Kernel and disjoint-subspace rank bounds for central elements modulo $I_\alpha$**: if
  `z : Module.End D V` lies outside `rankLtIdeal D V α hα` and all its commutators `⁅z, a⁆` lie
  in `rankLtIdeal D V α hα`, then `Module.rank D (LinearMap.ker z) < α`
  (`Module.End.rank_ker_lt_of_commutator_mem_rankLtIdeal`) and every subspace `W ≤ V` disjoint from
  `W.map z` satisfies `Module.rank D W < α`
  (`Module.End.rank_lt_of_disjoint_map_of_commutator_mem_rankLtIdeal`).
- **Center of the quotient algebra $\mathrm{End}_F(V) / I_\alpha$**: over any field `F`, every
  `z : Module.End F V` commuting with all endomorphisms modulo `rankLtIdeal F V α hα` differs from
  a scalar endomorphism by an element of `rankLtIdeal F V α hα`
  (`Module.End.exists_sub_smul_id_mem_rankLtIdeal_of_commutator_mem`). Equivalently, the center of
  `Module.End F V ⧸ rankLtIdeal F V α hα` consists exactly of the images of scalar endomorphisms
  (`Module.End.mem_center_quotient_rankLtIdeal_iff`), coincides as a set with the quotient image of
  `scalarLieIdeal F V ⊔ rankLtLieIdeal F V α hα`
  (`Module.End.center_quotient_rankLtIdeal_eq_image`), and equals `⊥` as an `F`-subalgebra
  (`Module.End.subalgebraCenter_quotient_rankLtIdeal_eq_bot`).

## Main declarations

* `Module.End.isPrime_rankLtIdeal`, `Module.End.isPrimeRing_quotient_rankLtIdeal`.
* `Module.End.rank_ker_lt_of_commutator_mem_rankLtIdeal`.
* `Module.End.rank_lt_of_disjoint_map_of_commutator_mem_rankLtIdeal`.
* `Module.End.exists_sub_smul_id_mem_rankLtIdeal_of_commutator_mem`,
  `Module.End.mem_center_quotient_rankLtIdeal_iff`,
  `Module.End.center_quotient_rankLtIdeal_eq_image`,
  `Module.End.subalgebraCenter_quotient_rankLtIdeal_eq_bot`.

## Source correspondence

* `main.tex` (Section 1, lines 142–233):
  * Lemma 3 (lines 142–150) — `Module.End.isPrime_rankLtIdeal`,
    `Module.End.isPrimeRing_quotient_rankLtIdeal` (over any division ring `D`).
  * Lemma 4 (lines 157–183) — `Module.End.rank_ker_lt_of_commutator_mem_rankLtIdeal`
    (over any division ring `D`).
  * Lemma 5 (lines 185–195) —
    `Module.End.rank_lt_of_disjoint_map_of_commutator_mem_rankLtIdeal`
    (over any division ring `D`).
  * Proposition 1 (lines 153–155, 197–233) —
    `Module.End.exists_sub_smul_id_mem_rankLtIdeal_of_commutator_mem`,
    `Module.End.mem_center_quotient_rankLtIdeal_iff`,
    `Module.End.center_quotient_rankLtIdeal_eq_image`,
    `Module.End.subalgebraCenter_quotient_rankLtIdeal_eq_bot`
    (over any field `F`, without requiring characteristic $\neq 2$).
-/

public section

universe u v

namespace Papers.arxiv_2112_02431

namespace Module.End

/-! ### 1. Primality of `rankLtIdeal` and its quotient ring -/

section PrimeRankLtIdeal

variable {D : Type u} {V : Type v} [DivisionRing D] [AddCommGroup V] [Module D V]

/-- For an infinite-dimensional left vector space `V` over a division ring `D` and a cardinal
`ℵ₀ ≤ α ≤ Module.rank D V`, the rank-bounded two-sided ideal `rankLtIdeal D V α hα` is prime. -/
theorem isPrime_rankLtIdeal (hinf : ¬ Module.Finite D V) {α : Cardinal.{v}}
    (hα : Cardinal.aleph0 ≤ α) (hαV : α ≤ Module.rank D V) :
    (rankLtIdeal D V α hα).IsPrime := by
  rw [TwoSidedIdeal.isPrime_iff]
  refine ⟨rankLtIdeal_ne_top hα hαV, fun {I J} hIJ ↦ ?_⟩
  by_contra! hnot
  obtain ⟨p, hp_idem, hp_rank⟩ := exists_proj_rank_eq (D := D) (V := V) hαV
  have hmem : ∀ K : TwoSidedIdeal (Module.End D V), ¬ K ≤ rankLtIdeal D V α hα → p ∈ K := by
    intro K hK
    rcases twoSidedIdeal_eq_bot_or_eq_rankLtIdeal_or_eq_top hinf K with
      rfl | ⟨β, hβ, _, rfl⟩ | rfl
    · exact (hK bot_le).elim
    · have hαβ : α < β := lt_of_not_ge fun hβα ↦ hK (rankLtIdeal_mono hβα)
      exact mem_rankLtIdeal_iff.mpr (hp_rank.trans_lt hαβ)
    · exact TwoSidedIdeal.mem_top _
  have hp_mul : p * p ∈ I * J := TwoSidedIdeal.mul_mem_mul (hmem I hnot.1) (hmem J hnot.2)
  have hp_in : p ∈ rankLtIdeal D V α hα := hp_idem ▸ hIJ hp_mul
  rw [mem_rankLtIdeal_iff, hp_rank] at hp_in
  exact hp_in.false

/-- For an infinite-dimensional left vector space `V` over a division ring `D` and a cardinal
`ℵ₀ ≤ α ≤ Module.rank D V`, the quotient ring `Module.End D V ⧸ rankLtIdeal D V α hα` is a prime
ring. -/
theorem isPrimeRing_quotient_rankLtIdeal (hinf : ¬ Module.Finite D V) {α : Cardinal.{v}}
    (hα : Cardinal.aleph0 ≤ α) (hαV : α ≤ Module.rank D V) :
    IsPrimeRing (Module.End D V ⧸ rankLtIdeal D V α hα) :=
  TwoSidedIdeal.isPrime_iff_isPrimeRing_quotient.mp (isPrime_rankLtIdeal hinf hα hαV)

end PrimeRankLtIdeal

/-! ### 2. Kernel and disjoint-subspace rank bounds for central elements modulo $I_\alpha$ -/

section CentralModuloRankBounds

variable {D : Type u} {V : Type v} [DivisionRing D] [AddCommGroup V] [Module D V]

/-- If `z : Module.End D V` lies outside `rankLtIdeal D V α hα` and all commutators `⁅z, a⁆` belong
to `rankLtIdeal D V α hα`, then `Module.rank D (LinearMap.ker z) < α`. -/
theorem rank_ker_lt_of_commutator_mem_rankLtIdeal (hinf : ¬ Module.Finite D V)
    {α : Cardinal.{v}} (hα : Cardinal.aleph0 ≤ α)
    {z : Module.End D V} (hz_not : z ∉ rankLtIdeal D V α hα)
    (hz_comm : ∀ a : Module.End D V, ⁅z, a⁆ ∈ rankLtIdeal D V α hα) :
    Module.rank D (LinearMap.ker z) < α := by
  let S : Set (Module.End D V) :=
    {x | ∃ φ ∈ rankLtIdeal D V α hα, ∃ a : Module.End D V, x = φ + a * z}
  let I : TwoSidedIdeal (Module.End D V) :=
    TwoSidedIdeal.mk' S
      ⟨0, (rankLtIdeal D V α hα).zero_mem, 0, by simp⟩
      (by
        rintro _ _ ⟨φ₁, hφ₁, a₁, rfl⟩ ⟨φ₂, hφ₂, a₂, rfl⟩
        refine ⟨φ₁ + φ₂, (rankLtIdeal D V α hα).add_mem hφ₁ hφ₂, a₁ + a₂, ?_⟩
        rw [add_mul]
        abel)
      (by
        rintro _ ⟨φ, hφ, a, rfl⟩
        refine ⟨-φ, (rankLtIdeal D V α hα).neg_mem hφ, -a, ?_⟩
        rw [neg_add, neg_mul])
      (by
        rintro b _ ⟨φ, hφ, a, rfl⟩
        refine ⟨b * φ, (rankLtIdeal D V α hα).mul_mem_left b φ hφ, b * a, ?_⟩
        rw [mul_add, mul_assoc])
      (by
        rintro _ b ⟨φ, hφ, a, rfl⟩
        refine ⟨φ * b + a * ⁅z, b⁆,
          (rankLtIdeal D V α hα).add_mem ((rankLtIdeal D V α hα).mul_mem_right φ b hφ)
            ((rankLtIdeal D V α hα).mul_mem_left a ⁅z, b⁆ (hz_comm b)),
          a * b, ?_⟩
        change (φ + a * z) * b = φ * b + a * (z * b - b * z) + a * b * z
        rw [add_mul, mul_sub, mul_assoc, mul_assoc, add_assoc, sub_add_cancel])
  have hI_mem : ∀ x, x ∈ I ↔ ∃ φ ∈ rankLtIdeal D V α hα, ∃ a : Module.End D V, x = φ + a * z :=
    fun x ↦ TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x
  have hzI : z ∈ I := (hI_mem z).mpr ⟨0, (rankLtIdeal D V α hα).zero_mem, 1, by simp⟩
  have hI_not_le : ¬ I ≤ rankLtIdeal D V α hα := fun hle ↦ hz_not (hle hzI)
  rcases twoSidedIdeal_eq_bot_or_eq_rankLtIdeal_or_eq_top hinf I with
    hbot | ⟨β, hβ, _, hI_eq⟩ | htop
  · exact (hI_not_le (hbot ▸ bot_le)).elim
  · by_contra hge
    push Not at hge
    have hαβ : α < β := lt_of_not_ge fun hβα ↦ hI_not_le (hI_eq ▸ rankLtIdeal_mono hβα)
    obtain ⟨s, hs_card, hs_indep⟩ := le_rank_iff_exists_linearIndependent.mp hge
    let V' : Submodule D V := (Submodule.span D s).map (LinearMap.ker z).subtype
    have hV'_le : V' ≤ LinearMap.ker z := Submodule.map_subtype_le _ _
    have hV'_rank : Module.rank D V' = α := by
      rw [← (Submodule.equivMapOfInjective (LinearMap.ker z).subtype
        (Submodule.injective_subtype _) (Submodule.span D s)).rank_eq,
        rank_span_set hs_indep, hs_card]
    obtain ⟨p, _, hp_range, hp_fix⟩ := exists_proj_range_eq V'
    have hpI : p ∈ I := by
      rw [hI_eq, mem_rankLtIdeal_iff, hp_range, hV'_rank]
      exact hαβ
    obtain ⟨φ, hφ, a, rfl⟩ := (hI_mem p).mp hpI
    have hV'_le_range : V' ≤ LinearMap.range φ := by
      intro v hv
      have hzv : z v = 0 := LinearMap.mem_ker.mp (hV'_le hv)
      refine ⟨v, ?_⟩
      have hpv : φ v + a (z v) = v := hp_fix v hv
      simpa [hzv] using hpv
    have hlt : α < α := by
      calc
        α = Module.rank D V' := hV'_rank.symm
        _ ≤ Module.rank D (LinearMap.range φ) := Submodule.rank_mono hV'_le_range
        _ < α := mem_rankLtIdeal_iff.mp hφ
    exact hlt.false
  · have h1I : (1 : Module.End D V) ∈ I := htop ▸ TwoSidedIdeal.mem_top _
    obtain ⟨φ, hφ, a, h1_eq⟩ := (hI_mem 1).mp h1I
    have hker_le : LinearMap.ker z ≤ LinearMap.range φ := by
      intro v hv
      have hzv : z v = 0 := LinearMap.mem_ker.mp hv
      refine ⟨v, ?_⟩
      have h1v : φ v + a (z v) = v := by
        change (φ + a * z) v = v
        rw [← h1_eq]
        rfl
      simpa [hzv] using h1v
    exact (Submodule.rank_mono hker_le).trans_lt (mem_rankLtIdeal_iff.mp hφ)

/-- If `z : Module.End D V` lies outside `rankLtIdeal D V α hα` and all commutators `⁅z, a⁆` belong
to `rankLtIdeal D V α hα`, then every subspace `W : Submodule D V` disjoint from `W.map z` has
`Module.rank D W < α`. -/
theorem rank_lt_of_disjoint_map_of_commutator_mem_rankLtIdeal (hinf : ¬ Module.Finite D V)
    {α : Cardinal.{v}} (hα : Cardinal.aleph0 ≤ α)
    {z : Module.End D V} (hz_not : z ∉ rankLtIdeal D V α hα)
    (hz_comm : ∀ a : Module.End D V, ⁅z, a⁆ ∈ rankLtIdeal D V α hα)
    {W : Submodule D V} (hW : Disjoint W (W.map z)) :
    Module.rank D W < α := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (W ⊔ W.map z)
  have hcompl : IsCompl (W.map z) (W ⊔ C) := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro x hx_map hx_sup
      obtain ⟨w, hw, c, hc, rfl⟩ := Submodule.mem_sup.mp hx_sup
      have hc_in : c ∈ W ⊔ W.map z := by
        have hsub : (w + c) - w = c := add_sub_cancel_left w c
        rw [← hsub]
        exact (W ⊔ W.map z).sub_mem (Submodule.mem_sup_right hx_map) (Submodule.mem_sup_left hw)
      have hc0 : c = 0 := Submodule.disjoint_def.mp hC.disjoint c hc_in hc
      rw [hc0, add_zero] at hx_map ⊢
      exact Submodule.disjoint_def.mp hW w hw hx_map
    · rw [codisjoint_iff, ← sup_assoc, sup_comm (W.map z) W, hC.sup_eq_top]
  let φ : Module.End D V := (W.map z).projection (W ⊔ C) hcompl
  have hφ_W : ∀ w ∈ W, φ w = 0 := fun w hw ↦
    Submodule.projection_apply_of_mem_right hcompl (Submodule.mem_sup_left hw)
  have hφ_map : ∀ y ∈ W.map z, φ y = y := fun y hy ↦
    Submodule.projection_apply_of_mem_left hcompl hy
  have hmap_le : W.map z ≤ LinearMap.range (-⁅z, φ⁆) := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hy
    refine ⟨w, ?_⟩
    change -(z (φ w) - φ (z w)) = z w
    rw [hφ_W w hw, map_zero, hφ_map (z w) (Submodule.mem_map_of_mem hw), zero_sub, neg_neg]
  have hrank_map : Module.rank D (W.map z) < α :=
    (Submodule.rank_mono hmap_le).trans_lt
      (mem_rankLtIdeal_iff.mp ((rankLtIdeal D V α hα).neg_mem (hz_comm φ)))
  let f : W →ₗ[D] V := z.domRestrict W
  have hrange_f : LinearMap.range f = W.map z := by
    ext y
    simp only [f, LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists,
      Submodule.mem_map, exists_prop]
  have hker_f : Module.rank D (LinearMap.ker f) < α := by
    have hle : (LinearMap.ker f).map W.subtype ≤ LinearMap.ker z := by
      rintro v ⟨⟨w, hw⟩, hwf, rfl⟩
      exact LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hwf)
    rw [(Submodule.equivMapOfInjective W.subtype (Submodule.injective_subtype W)
      (LinearMap.ker f)).rank_eq]
    exact (Submodule.rank_mono hle).trans_lt
      (rank_ker_lt_of_commutator_mem_rankLtIdeal hinf hα hz_not hz_comm)
  have hrn : Module.rank D (LinearMap.range f) + Module.rank D (LinearMap.ker f) =
      Module.rank D W :=
    LinearMap.rank_range_add_rank_ker f
  rw [← hrn, hrange_f]
  exact Cardinal.add_lt_of_lt hα hrank_map hker_f

end CentralModuloRankBounds

/-! ### 3. Center of the quotient algebra $\mathrm{End}_F(V) / I_\alpha$ -/

section QuotientCenter

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

private lemma exists_maximal_disjoint_map (z : Module.End F V) :
    ∃ W : Submodule F V, Maximal (fun U : Submodule F V ↦ Disjoint U (U.map z)) W := by
  let S : Set (Submodule F V) := {U | Disjoint U (U.map z)}
  obtain ⟨W, _, hW_max⟩ := zorn_le_nonempty₀ S (by
    intro c hcS hchain U₀ hU₀
    refine ⟨sSup c, ?_, fun U hU ↦ le_sSup hU⟩
    change Disjoint (sSup c) ((sSup c).map z)
    rw [Submodule.disjoint_def]
    intro x hx hx_map
    have hne : c.Nonempty := ⟨U₀, hU₀⟩
    have hdir : DirectedOn (· ≤ ·) c := hchain.directedOn
    obtain ⟨U₁, hU₁, hx₁⟩ := (Submodule.mem_sSup_of_directed hne hdir).mp hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx_map
    obtain ⟨U₂, hU₂, hy₂⟩ := (Submodule.mem_sSup_of_directed hne hdir).mp hy
    obtain ⟨U, hU, hU₁U, hU₂U⟩ := hdir U₁ hU₁ U₂ hU₂
    exact Submodule.disjoint_def.mp (hcS hU) (z y) (hU₁U hx₁)
      (Submodule.mem_map_of_mem (hU₂U hy₂))) ⊥ (by simp [S])
  exact ⟨W, hW_max⟩

private lemma exists_pair_indep_mod {M : Submodule F V}
    (h2 : (2 : Cardinal.{v}) ≤ Module.rank F (V ⧸ M)) :
    ∃ v₀ v₁ : V, ∀ a b : F, a • v₀ + b • v₁ ∈ M → a = 0 ∧ b = 0 := by
  classical
  obtain ⟨s, hs_card, hs_indep⟩ := le_rank_iff_exists_linearIndependent.mp h2
  have h1lt : (1 : Cardinal.{v}) < Cardinal.mk s := by
    rw [hs_card]
    exact_mod_cast Nat.one_lt_two
  have : Nontrivial s := Cardinal.one_lt_iff_nontrivial.mp h1lt
  obtain ⟨q₀, q₁, hne⟩ := exists_pair_ne s
  obtain ⟨v₀, hv₀⟩ := Submodule.Quotient.mk_surjective M (q₀ : V ⧸ M)
  obtain ⟨v₁, hv₁⟩ := Submodule.Quotient.mk_surjective M (q₁ : V ⧸ M)
  refine ⟨v₀, v₁, fun a b hab ↦ ?_⟩
  have hq0 : a • (q₀ : V ⧸ M) + b • (q₁ : V ⧸ M) = 0 := by
    rw [← hv₀, ← hv₁]
    change M.mkQ (a • v₀ + b • v₁) = 0
    exact (Submodule.Quotient.mk_eq_zero M).mpr hab
  let g : s → F := fun q ↦ if q = q₀ then a else if q = q₁ then b else 0
  have hsum : ∑ q ∈ ({q₀, q₁} : Finset s), g q • (q : V ⧸ M) = 0 := by
    rw [Finset.sum_pair hne]
    simpa [g, hne.symm] using hq0
  have hg := linearIndependent_iff'.mp hs_indep {q₀, q₁} g hsum
  refine ⟨?_, ?_⟩
  · simpa [g] using hg q₀ (by simp)
  · simpa [g, hne.symm] using hg q₁ (by simp)

/-- If `V` is an infinite-dimensional vector space over a field `F`, `ℵ₀ ≤ α ≤ Module.rank F V`,
and `z : Module.End F V` satisfies `⁅z, a⁆ ∈ rankLtIdeal F V α hα` for every `a : Module.End F V`,
then there exists `t : F` such that `z - t • 1 ∈ rankLtIdeal F V α hα`. -/
theorem exists_sub_smul_id_mem_rankLtIdeal_of_commutator_mem (hinf : ¬ Module.Finite F V)
    {α : Cardinal.{v}} (hα : Cardinal.aleph0 ≤ α) (hαV : α ≤ Module.rank F V)
    (z : Module.End F V) (hz_comm : ∀ a : Module.End F V, ⁅z, a⁆ ∈ rankLtIdeal F V α hα) :
    ∃ t : F, z - t • (1 : Module.End F V) ∈ rankLtIdeal F V α hα := by
  by_cases hz : z ∈ rankLtIdeal F V α hα
  · exact ⟨0, by simpa using hz⟩
  obtain ⟨W, hW_max⟩ := exists_maximal_disjoint_map z
  have hW : Disjoint W (W.map z) := hW_max.prop
  have hW_rank : Module.rank F W < α :=
    rank_lt_of_disjoint_map_of_commutator_mem_rankLtIdeal hinf hα hz hz_comm hW
  let M : Submodule F V := W ⊔ W.map z
  have hmap_rank : Module.rank F (W.map z) < α := by
    have hrange : LinearMap.range (z.domRestrict W) = W.map z := by
      ext y
      simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists,
        Submodule.mem_map, exists_prop]
    rw [← hrange]
    exact (rank_range_le (z.domRestrict W)).trans_lt hW_rank
  have hM_rank : Module.rank F M < α :=
    (Submodule.rank_add_le_rank_add_rank W (W.map z)).trans_lt
      (Cardinal.add_lt_of_lt hα hW_rank hmap_rank)
  have h2_le : (2 : Cardinal.{v}) ≤ Module.rank F (V ⧸ M) := by
    by_contra hlt
    push Not at hlt
    have hq_lt : Module.rank F (V ⧸ M) < α :=
      hlt.trans (Cardinal.ofNat_lt_aleph0.trans_le hα)
    have hV_lt : Module.rank F V < α := by
      rw [← Submodule.rank_quotient_add_rank M]
      exact Cardinal.add_lt_of_lt hα hq_lt hM_rank
    exact hαV.not_gt hV_lt
  obtain ⟨v₀, v₁, hv01⟩ := exists_pair_indep_mod h2_le
  have h_eig : ∀ v : V, v ∉ M → ∃ t : F, z v - t • v ∈ M := by
    intro v hv
    let U : Submodule F V := W ⊔ F ∙ v
    have hnot_disj : ¬ Disjoint U (U.map z) := by
      intro hdisj
      have hUW : U ≤ W := hW_max.le_of_ge hdisj le_sup_left
      have hvW : v ∈ W := hUW (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))
      exact hv (Submodule.mem_sup_left hvW)
    rw [Submodule.disjoint_def] at hnot_disj
    push Not at hnot_disj
    obtain ⟨x, hxU, hx_map, hx0⟩ := hnot_disj
    obtain ⟨w', hw', _, hη, rfl⟩ := Submodule.mem_sup.mp hxU
    obtain ⟨η, rfl⟩ := Submodule.mem_span_singleton.mp hη
    obtain ⟨u, huU, hzu⟩ := Submodule.mem_map.mp hx_map
    obtain ⟨w, hw, _, hξ, rfl⟩ := Submodule.mem_sup.mp huU
    obtain ⟨ξ, rfl⟩ := Submodule.mem_span_singleton.mp hξ
    by_cases hξ0 : ξ = 0
    · rw [hξ0, zero_smul, add_zero] at hzu
      by_cases hη0 : η = 0
      · rw [hη0, zero_smul, add_zero] at hzu hx0
        have hw'0 : w' = 0 :=
          Submodule.disjoint_def.mp hW w' hw' (hzu ▸ Submodule.mem_map_of_mem hw)
        exact (hx0 hw'0).elim
      · exfalso
        have hv_eq : v = η⁻¹ • (z w - w') := by
          rw [hzu, add_sub_cancel_left, inv_smul_smul₀ hη0]
        rw [hv_eq] at hv
        exact hv (M.smul_mem η⁻¹ (M.sub_mem (Submodule.mem_sup_right (Submodule.mem_map_of_mem hw))
          (Submodule.mem_sup_left hw')))
    · refine ⟨ξ⁻¹ * η, ?_⟩
      have hstep : z v - (ξ⁻¹ * η) • v = ξ⁻¹ • (w' - z w) := by
        rw [map_add, map_smul] at hzu
        have hlin : ξ • z v - η • v = w' - z w := by
          calc
            ξ • z v - η • v = (z w + ξ • z v) - z w - η • v := by abel
            _ = (w' + η • v) - z w - η • v := by rw [hzu]
            _ = w' - z w := by abel
        rw [← hlin, smul_sub, inv_smul_smul₀ hξ0, smul_smul]
      rw [hstep]
      exact M.smul_mem ξ⁻¹ (M.sub_mem (Submodule.mem_sup_left hw')
        (Submodule.mem_sup_right (Submodule.mem_map_of_mem hw)))
  have h_eq_of_indep : ∀ {u₁ u₂ : V} {t₁ t₂ : F},
      (∀ a b : F, a • u₁ + b • u₂ ∈ M → a = 0 ∧ b = 0) →
      z u₁ - t₁ • u₁ ∈ M → z u₂ - t₂ • u₂ ∈ M → t₁ = t₂ := by
    intro u₁ u₂ t₁ t₂ hindep h₁ h₂
    have hsum_not : u₁ + u₂ ∉ M := fun hmem ↦
      one_ne_zero (hindep 1 1 (by simpa using hmem)).1
    obtain ⟨t₃, h₃⟩ := h_eig (u₁ + u₂) hsum_not
    have hcomb : (t₃ - t₁) • u₁ + (t₃ - t₂) • u₂ ∈ M := by
      have heq : (t₃ - t₁) • u₁ + (t₃ - t₂) • u₂ =
          (z u₁ - t₁ • u₁) + (z u₂ - t₂ • u₂) - (z (u₁ + u₂) - t₃ • (u₁ + u₂)) := by
        rw [map_add, smul_add, sub_smul, sub_smul]
        abel
      rw [heq]
      exact M.sub_mem (M.add_mem h₁ h₂) h₃
    obtain ⟨heq₁, heq₂⟩ := hindep (t₃ - t₁) (t₃ - t₂) hcomb
    exact (sub_eq_zero.mp heq₁).symm.trans (sub_eq_zero.mp heq₂)
  have hv₀ : v₀ ∉ M := fun hmem ↦ one_ne_zero (hv01 1 0 (by simpa using hmem)).1
  have hv₁ : v₁ ∉ M := fun hmem ↦ one_ne_zero (hv01 0 1 (by simpa using hmem)).2
  obtain ⟨t, ht₀⟩ := h_eig v₀ hv₀
  obtain ⟨t₁, ht₁⟩ := h_eig v₁ hv₁
  have ht₁_eq : t = t₁ := h_eq_of_indep hv01 ht₀ ht₁
  subst ht₁_eq
  have h_all_not : ∀ v : V, v ∉ M → z v - t • v ∈ M := by
    intro v hv
    obtain ⟨tv, htv⟩ := h_eig v hv
    have htv_eq : tv = t := by
      by_cases hind : ∀ a b : F, a • v + b • v₀ ∈ M → a = 0 ∧ b = 0
      · exact h_eq_of_indep hind htv ht₀
      · push Not at hind
        obtain ⟨a, b, hab_mem, hab_ne⟩ := hind
        have ha : a ≠ 0 := by
          intro ha0
          rw [ha0, zero_smul, zero_add] at hab_mem
          have hb : b ≠ 0 := hab_ne ha0
          exact hv₀ (by simpa [inv_smul_smul₀ hb] using M.smul_mem b⁻¹ hab_mem)
        have hb : b ≠ 0 := by
          intro hb0
          rw [hb0, zero_smul, add_zero] at hab_mem
          exact hv (by simpa [inv_smul_smul₀ ha] using M.smul_mem a⁻¹ hab_mem)
        refine h_eq_of_indep ?_ htv ht₁
        intro c d hcd_mem
        have hrel : (-(c * b)) • v₀ + (a * d) • v₁ ∈ M := by
          have heq : (-(c * b)) • v₀ + (a * d) • v₁ =
              a • (c • v + d • v₁) - c • (a • v + b • v₀) := by
            rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
              mul_comm a c, neg_smul]
            abel
          rw [heq]
          exact M.sub_mem (M.smul_mem a hcd_mem) (M.smul_mem c hab_mem)
        obtain ⟨hcb, had⟩ := hv01 (-(c * b)) (a * d) hrel
        rw [neg_eq_zero, mul_eq_zero] at hcb
        rw [mul_eq_zero] at had
        exact ⟨hcb.resolve_right hb, had.resolve_left ha⟩
    rwa [← htv_eq]
  have h_all : ∀ v : V, z v - t • v ∈ M := by
    intro v
    by_cases hv : v ∈ M
    · have hnot : v + v₀ ∉ M := fun hmem ↦
        hv₀ (by simpa [add_sub_cancel_left] using M.sub_mem hmem hv)
      have heq : z v - t • v = (z (v + v₀) - t • (v + v₀)) - (z v₀ - t • v₀) := by
        rw [map_add, smul_add]
        abel
      rw [heq]
      exact M.sub_mem (h_all_not (v + v₀) hnot) ht₀
    · exact h_all_not v hv
  refine ⟨t, mem_rankLtIdeal_iff.mpr ?_⟩
  have hle : LinearMap.range (z - t • (1 : Module.End F V)) ≤ M := by
    rintro _ ⟨v, rfl⟩
    exact h_all v
  exact (Submodule.rank_mono hle).trans_lt hM_rank

/-- For an infinite-dimensional vector space `V` over a field `F` and a cardinal
`ℵ₀ ≤ α ≤ Module.rank F V`, an element `x` of `Module.End F V ⧸ rankLtIdeal F V α hα` lies in the
ring center if and only if it is the quotient image of a scalar endomorphism `c • 1`. -/
theorem mem_center_quotient_rankLtIdeal_iff (hinf : ¬ Module.Finite F V)
    {α : Cardinal.{v}} (hα : Cardinal.aleph0 ≤ α) (hαV : α ≤ Module.rank F V)
    (x : Module.End F V ⧸ rankLtIdeal F V α hα) :
    x ∈ Subring.center (Module.End F V ⧸ rankLtIdeal F V α hα) ↔
      ∃ c : F, x = TwoSidedIdeal.Quotient.mk (rankLtIdeal F V α hα) (c • (1 : Module.End F V)) := by
  constructor
  · intro hx
    obtain ⟨z, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective (rankLtIdeal F V α hα) x
    have hz_comm : ∀ a : Module.End F V, ⁅z, a⁆ ∈ rankLtIdeal F V α hα := by
      intro a
      have hcomm :=
        Subring.mem_center_iff.mp hx (TwoSidedIdeal.Quotient.mk (rankLtIdeal F V α hα) a)
      rw [← TwoSidedIdeal.Quotient.eq_zero_iff_mem]
      change TwoSidedIdeal.Quotient.mk (rankLtIdeal F V α hα) (z * a - a * z) = 0
      rw [map_sub, map_mul, map_mul, hcomm, sub_self]
    obtain ⟨c, hc⟩ := exists_sub_smul_id_mem_rankLtIdeal_of_commutator_mem hinf hα hαV z hz_comm
    exact ⟨c, TwoSidedIdeal.Quotient.eq.mpr hc⟩
  · rintro ⟨c, rfl⟩
    rw [Subring.mem_center_iff]
    intro y
    obtain ⟨a, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective (rankLtIdeal F V α hα) y
    rw [← map_mul, ← map_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

/-- For an infinite-dimensional vector space `V` over a field `F` and a cardinal
`ℵ₀ ≤ α ≤ Module.rank F V`, the center of `Module.End F V ⧸ rankLtIdeal F V α hα` as an
`F`-subalgebra equals `⊥`. -/
theorem subalgebraCenter_quotient_rankLtIdeal_eq_bot (hinf : ¬ Module.Finite F V)
    {α : Cardinal.{v}} (hα : Cardinal.aleph0 ≤ α) (hαV : α ≤ Module.rank F V) :
    Subalgebra.center F (Module.End F V ⧸ rankLtIdeal F V α hα) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hx' : x ∈ Subring.center (Module.End F V ⧸ rankLtIdeal F V α hα) :=
    Subring.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp hx)
  obtain ⟨c, rfl⟩ := (mem_center_quotient_rankLtIdeal_iff hinf hα hαV x).mp hx'
  rw [Algebra.mem_bot]
  refine ⟨c, ?_⟩
  change Ideal.Quotient.mk (rankLtIdeal F V α hα).asIdeal (algebraMap F (Module.End F V) c) =
    TwoSidedIdeal.Quotient.mk (rankLtIdeal F V α hα) (c • (1 : Module.End F V))
  rw [TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk, Algebra.algebraMap_eq_smul_one]

section QuotientCenterLie

attribute [local instance 100] LieRing.ofAssociativeRing

/-- For an infinite-dimensional vector space `V` over a field `F` and a cardinal
`ℵ₀ ≤ α ≤ Module.rank F V`, the underlying set of the center of
`Module.End F V ⧸ rankLtIdeal F V α hα` equals the quotient image of
`scalarLieIdeal F V ⊔ rankLtLieIdeal F V α hα`. -/
theorem center_quotient_rankLtIdeal_eq_image (hinf : ¬ Module.Finite F V)
    {α : Cardinal.{v}} (hα : Cardinal.aleph0 ≤ α) (hαV : α ≤ Module.rank F V) :
    (Subring.center (Module.End F V ⧸ rankLtIdeal F V α hα) :
        Set (Module.End F V ⧸ rankLtIdeal F V α hα)) =
      (TwoSidedIdeal.Quotient.mk (rankLtIdeal F V α hα)) ''
        ((scalarLieIdeal F V ⊔ rankLtLieIdeal F V α hα : LieIdeal F (Module.End F V)) :
          Set (Module.End F V)) := by
  ext x
  rw [SetLike.mem_coe, mem_center_quotient_rankLtIdeal_iff hinf hα hαV x]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c • (1 : Module.End F V), ?_, rfl⟩
    exact LieSubmodule.mem_sup_left (mem_scalarLieIdeal_iff.mpr ⟨c, rfl⟩)
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := (LieSubmodule.mem_sup _ _ _).mp hy
    obtain ⟨c, rfl⟩ := mem_scalarLieIdeal_iff.mp hu
    have hv' : v ∈ rankLtIdeal F V α hα := mem_rankLtIdeal_iff.mpr (mem_rankLtLieIdeal_iff.mp hv)
    refine ⟨c, ?_⟩
    rw [map_add, TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr hv', add_zero]

end QuotientCenterLie

end QuotientCenter

end Module.End

end Papers.arxiv_2112_02431
