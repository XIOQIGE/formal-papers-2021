module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farrokh Labib, "Stabilizer rank and
   higher-order Fourier analysis", arXiv:2107.10551, https://arxiv.org/abs/2107.10551, DOI:
   https://doi.org/10.22331/q-2022-02-09-645. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Data.Finset.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2107_10551.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2107_10551.MagicStates
import Papers.arxiv_2107_10551.NonclassicalPoly
import Papers.arxiv_2107_10551.PolyRank
import Papers.arxiv_2107_10551.QubitCliffordConverse
import Papers.arxiv_2107_10551.StabilizerStates

/-!
# Large Affine Subspace Claim and Main Linear Stabilizer-Rank Theorem (Sections 1 & 5)

This module proves Claim 5.1 (`lem:large_affine_subspace`, Peleg–Shpilka–Volk 2021) and
Theorem 1.1 (`thm:main`), the main result of Farrokh Labib,
*Stabilizer rank and higher-order Fourier analysis* (`arXiv:2107.10551`), establishing a linear
lower bound `χ(|ψ_U⟩^{⊗ n}) ≥ c_p n` (`c_p > 0` depending only on `p`) on the stabilizer rank
of the `n`-qudit magic state in every prime dimension `p`.

## Main results

* `large_affine_subspace`: Claim 5.1 (`lem:large_affine_subspace`, Peleg–Shpilka–Volk 2021) —
  given `r ≤ n / 2` affine subspaces `H₁, …, Hᵣ ⊆ 𝔽_p^n`, there is a nonempty affine subspace
  `U` of dimension at least `n - 2 r` and `S ⊆ Fin r` on which each indicator `1_{Hᵢ}` is
  constant (`1` for `i ∈ S`, `0` for `i ∉ S`).
* `stabilizerRank_linear_of_cubic_correlation`: unified engine combining Propositions 3.10 and 4.2,
  Lemma 3.11, Lemma 3.13, Theorem 3.2/3.3 (`stabilizerState_structure`), and Claim 5.1.
* `main_theorem_p2`, `main_theorem_p2_clifford`, `main_theorem_p3`, `main_theorem_p_gt_3`,
  `main_theorem`: Theorem 1.1 (`thm:main`) for `p = 2` (both Pauli and Clifford-circuit stabilizer
  ranks), `p = 3`, every prime `p > 3`, and unified over all primes `p`.
* Concrete non-degenerate joint-hypothesis non-vacuity witnesses for the main objects and theorems.
-/

public section

namespace Papers.arxiv_2107_10551

/-! ### Claim 5.1 (`lem:large_affine_subspace`, Peleg–Shpilka–Volk 2021) -/

section LargeAffineSubspace

variable {p n : ℕ} [hp : Fact p.Prime]

/-- Claim 5.1 (`lem:large_affine_subspace`, Peleg–Shpilka–Volk 2021): given `r` affine subspaces
`H₁, …, Hᵣ ⊆ 𝔽_p^n` with `2 r ≤ n`, there exist a nonempty affine subspace `U ⊆ 𝔽_p^n` of
dimension at least `n - 2 r` and a subset `S ⊆ Fin r` such that for all `x ∈ U` and all `i`,
`x ∈ H i ↔ i ∈ S`. -/
theorem large_affine_subspace {r : ℕ}
    (H : Fin r → AffineSubspace (ZMod p) (Fin n → ZMod p)) (hr : 2 * r ≤ n) :
    ∃ (U : AffineSubspace (ZMod p) (Fin n → ZMod p)) (S : Finset (Fin r)),
      (U : Set (Fin n → ZMod p)).Nonempty ∧
      n - 2 * r ≤ Module.finrank (ZMod p) U.direction ∧
      ∀ (x : Fin n → ZMod p), x ∈ U → ∀ (i : Fin r), x ∈ H i ↔ i ∈ S := by
  classical
  -- Step 1: Pigeonhole on `E : 𝔽_p^n → (Fin r → Bool)`
  let E : (Fin n → ZMod p) → (Fin r → Bool) := fun x i ↦ decide (x ∈ H i)
  let fiber : (Fin r → Bool) → Finset (Fin n → ZMod p) :=
    fun α ↦ Finset.univ.filter (fun x ↦ E x = α)
  have hsum_fibers : ∑ α : Fin r → Bool, (fiber α).card = p ^ n := by
    have hcard := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin n → ZMod p)))
      (t := (Finset.univ : Finset (Fin r → Bool)))
      (f := E) (fun x _ ↦ Finset.mem_univ (E x))
    rw [Finset.card_univ, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at hcard
    exact hcard.symm
  have hne_bool : (Finset.univ : Finset (Fin r → Bool)).Nonempty :=
    ⟨fun _ ↦ false, Finset.mem_univ _⟩
  rcases Finset.exists_max_image Finset.univ (fun α ↦ (fiber α).card) hne_bool with ⟨α₀, _, hmax⟩
  have hfiber_ge : p ^ (n - r) ≤ (fiber α₀).card := by
    have hle : p ^ n ≤ 2 ^ r * (fiber α₀).card := by
      calc
        p ^ n = ∑ α : Fin r → Bool, (fiber α).card := hsum_fibers.symm
        _ ≤ ∑ _α : Fin r → Bool, (fiber α₀).card :=
          Finset.sum_le_sum fun α _ ↦ hmax α (Finset.mem_univ α)
        _ = 2 ^ r * (fiber α₀).card := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi]
          simp
    have hp2 : 2 ^ r ≤ p ^ r := Nat.pow_le_pow_left hp.out.two_le r
    have hmul : 2 ^ r * p ^ (n - r) ≤ 2 ^ r * (fiber α₀).card := by
      calc
        2 ^ r * p ^ (n - r) ≤ p ^ r * p ^ (n - r) := Nat.mul_le_mul_right _ hp2
        _ = p ^ n := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
        _ ≤ 2 ^ r * (fiber α₀).card := hle
    exact Nat.le_of_mul_le_mul_left hmul (by positivity : 0 < 2 ^ r)
  have hfiber_pos : 0 < (fiber α₀).card := lt_of_lt_of_le (pow_pos hp.out.pos _) hfiber_ge
  rcases Finset.card_pos.mp hfiber_pos with ⟨x₀, hx₀_fib⟩
  have hx₀E : E x₀ = α₀ := (Finset.mem_filter.mp hx₀_fib).2
  -- Step 2: Intersect `H i` over `S = { i | α₀ i = true }`
  let S : Finset (Fin r) := Finset.univ.filter (fun i ↦ α₀ i = true)
  have hx₀_in_S : ∀ i ∈ S, x₀ ∈ H i := by
    intro i hi
    have hαi : α₀ i = true := (Finset.mem_filter.mp hi).2
    have hdec : decide (x₀ ∈ H i) = true := (congrFun hx₀E i).trans hαi
    exact of_decide_eq_true hdec
  let V : AffineSubspace (ZMod p) (Fin n → ZMod p) :=
    AffineSubspace.mk' x₀ (⨅ i ∈ S, (H i).direction)
  have hmemV_iff : ∀ x : Fin n → ZMod p, x ∈ V ↔ ∀ i ∈ S, x ∈ H i := by
    intro x
    constructor
    · intro hx i hi
      have hdir : x - x₀ ∈ ⨅ j ∈ S, (H j).direction := by
        change x -ᵥ x₀ ∈ ⨅ j ∈ S, (H j).direction at hx
        rwa [vsub_eq_sub] at hx
      have hdi : x - x₀ ∈ (H i).direction := by
        rw [Submodule.mem_iInf] at hdir
        have h1 := hdir i
        rw [Submodule.mem_iInf] at h1
        exact h1 hi
      have hm : (x - x₀) +ᵥ x₀ ∈ H i :=
        AffineSubspace.vadd_mem_of_mem_direction hdi (hx₀_in_S i hi)
      simpa [vadd_eq_add] using hm
    · intro hx
      change x -ᵥ x₀ ∈ ⨅ i ∈ S, (H i).direction
      rw [vsub_eq_sub, Submodule.mem_iInf]
      intro i
      rw [Submodule.mem_iInf]
      intro hi
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction (hx i hi) (hx₀_in_S i hi)
  have hfib_sub_V : ∀ x ∈ fiber α₀, x ∈ V := by
    intro x hx
    rw [hmemV_iff]
    intro i hi
    have hEx : E x = α₀ := (Finset.mem_filter.mp hx).2
    have hαi : α₀ i = true := (Finset.mem_filter.mp hi).2
    have hdec : decide (x ∈ H i) = true := (congrFun hEx i).trans hαi
    exact of_decide_eq_true hdec
  have hx₀V : x₀ ∈ V := hfib_sub_V x₀ hx₀_fib
  have hdimV : n - r ≤ Module.finrank (ZMod p) V.direction := by
    have hcard_le : (fiber α₀).card ≤ Nat.card V := by
      have hsub : fiber α₀ ⊆ Finset.univ.filter (fun x : Fin n → ZMod p ↦ x ∈ V) := fun x hx ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, hfib_sub_V x hx⟩
      have hle := Finset.card_le_card hsub
      have hcardV : (Finset.univ.filter (fun x : Fin n → ZMod p ↦ x ∈ V)).card = Nat.card V := by
        rw [← Fintype.card_subtype, Nat.card_eq_fintype_card]
      exact hcardV ▸ hle
    have hpow_le : p ^ (n - r) ≤ p ^ Module.finrank (ZMod p) V.direction := by
      rw [← natCard_affineSubspace ⟨x₀, hx₀V⟩]
      exact le_trans hfiber_ge hcard_le
    exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp hpow_le
  -- Step 3: For each `i ∉ S`, pick a separating linear functional `ℓ_i` with
  -- `∀ y ∈ H i, ℓ_i (y - x₀) ≠ 0`
  have hex_sep : ∀ i : Fin r, ∃ ℓ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p,
      i ∉ S → ∀ y ∈ H i, ℓ (y - x₀) ≠ 0 := by
    intro i
    by_cases hiS : i ∈ S
    · exact ⟨0, fun h ↦ absurd hiS h⟩
    · have hx₀_not : x₀ ∉ H i := by
        intro hm
        have htrue : α₀ i = true := by
          rw [← hx₀E]; exact decide_eq_true hm
        exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, htrue⟩)
      by_cases hHne : (H i : Set (Fin n → ZMod p)).Nonempty
      · rcases hHne with ⟨yi, hyi⟩
        let Wi : Submodule (ZMod p) (Fin n → ZMod p) := (H i).direction
        have hq_ne : Submodule.Quotient.mk (p := Wi) (yi - x₀) ≠ 0 := by
          intro hq0
          have hmem : yi - x₀ ∈ Wi := (Submodule.Quotient.mk_eq_zero Wi).mp hq0
          have hneg : x₀ - yi ∈ Wi := by
            have : -(yi - x₀) ∈ Wi := Wi.neg_mem hmem
            simpa [neg_sub] using this
          have hx₀_in : x₀ ∈ H i := by
            have h1 : (x₀ - yi) +ᵥ yi ∈ H i :=
              AffineSubspace.vadd_mem_of_mem_direction hneg hyi
            simpa [vadd_eq_add] using h1
          exact hx₀_not hx₀_in
        let ι : ZMod p →ₗ[ZMod p] ((Fin n → ZMod p) ⧸ Wi) :=
          LinearMap.smulRight LinearMap.id (Submodule.Quotient.mk (p := Wi) (yi - x₀))
        have hι_ker : LinearMap.ker ι = ⊥ := by
          rw [Submodule.eq_bot_iff]
          intro c hc
          rw [LinearMap.mem_ker] at hc
          change c • Submodule.Quotient.mk (p := Wi) (yi - x₀) = 0 at hc
          exact (smul_eq_zero.mp hc).resolve_right hq_ne
        rcases LinearMap.exists_leftInverse_of_injective ι hι_ker with ⟨g, hg⟩
        refine ⟨g.comp Wi.mkQ, fun _ y hy ↦ ?_⟩
        have hdiff_mem : y - yi ∈ Wi := by
          simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hy hyi
        have hdecomp : y - x₀ = (y - yi) + (yi - x₀) := by abel
        change g (Wi.mkQ (y - x₀)) ≠ 0
        rw [hdecomp, map_add, map_add]
        have hmk0 : Wi.mkQ (y - yi) = 0 := (Submodule.Quotient.mk_eq_zero Wi).mpr hdiff_mem
        rw [hmk0, map_zero, zero_add]
        have hg1 : g (Submodule.Quotient.mk (p := Wi) (yi - x₀)) = 1 := by
          have := LinearMap.congr_fun hg 1
          simpa [ι] using this
        change g (Submodule.Quotient.mk (p := Wi) (yi - x₀)) ≠ 0
        rw [hg1]
        exact one_ne_zero
      · refine ⟨0, fun _ y hy ↦ absurd ⟨y, hy⟩ hHne⟩
  choose ℓ hℓ using hex_sep
  -- Step 4: Cut `V` by the `≤ r` linear equations `ℓ_i (x - x₀) = 0` (`i ∉ S`)
  let Φ : V.direction →ₗ[ZMod p] (Fin r → ZMod p) :=
    { toFun := fun v i ↦ if i ∈ S then 0 else ℓ i v.1
      map_add' := fun u v ↦ by
        ext i; by_cases hi : i ∈ S <;> simp [hi, map_add]
      map_smul' := fun c u ↦ by
        ext i; by_cases hi : i ∈ S <;> simp [hi, map_smul] }
  let WU : Submodule (ZMod p) (Fin n → ZMod p) := (LinearMap.ker Φ).map V.direction.subtype
  let U : AffineSubspace (ZMod p) (Fin n → ZMod p) := AffineSubspace.mk' x₀ WU
  have hx₀U : x₀ ∈ U := AffineSubspace.self_mem_mk' x₀ WU
  have hdimU : n - 2 * r ≤ Module.finrank (ZMod p) U.direction := by
    rw [AffineSubspace.direction_mk',
      Submodule.finrank_map_subtype_eq V.direction (LinearMap.ker Φ)]
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    have hrange_le : Module.finrank (ZMod p) (LinearMap.range Φ) ≤ r := by
      have h1 := Submodule.finrank_le (LinearMap.range Φ)
      simp only [Module.finrank_pi, Fintype.card_fin] at h1
      exact h1
    omega
  refine ⟨U, S, ⟨x₀, hx₀U⟩, hdimU, fun x hxU i ↦ ?_⟩
  have hx_dir : x - x₀ ∈ WU := by
    change x -ᵥ x₀ ∈ WU at hxU
    rwa [vsub_eq_sub] at hxU
  rcases hx_dir with ⟨v, hv_ker, hv_eq⟩
  have hv1 : v.1 = x - x₀ := hv_eq
  have hxV : x ∈ V := by
    have h1 : v.1 +ᵥ x₀ ∈ V := AffineSubspace.vadd_mem_of_mem_direction v.2 hx₀V
    simpa [vadd_eq_add, hv1] using h1
  constructor
  · intro hxHi
    by_contra hiS
    have hΦ0 : Φ v i = 0 := congrFun hv_ker i
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, hiS, ↓reduceIte, hv1] at hΦ0
    exact hℓ i hiS x hxHi hΦ0
  · intro hiS
    exact (hmemV_iff x).mp hxV i hiS

end LargeAffineSubspace

/-! ### Unified Linear Stabilizer-Rank Engine and Main Theorem 1.1 (`thm:main`) -/

section MainTheoremEngine

variable {p : ℕ} [hp : Fact p.Prime]

/-- Explicit linear constant `c_p > 0` depending only on the prime `p`, arising from the
Section 5 composition of Propositions 3.10 and 4.2 with Claim 5.1 and Lemmas 3.11 and 3.13. -/
private noncomputable def magicLinearConst (p : ℕ) : ℝ :=
  let K : ℕ := 1 + ⌈((3 - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ)⌉₊
  let α : ℝ :=
    Real.log (((p : ℝ) ^ 2) / ((2 * p - 1 : ℕ) : ℝ)) / (4 * (K : ℝ) * Real.log (p : ℝ))
  α / (4 * (p : ℝ) + 2)

/-- Every nonempty affine subspace `U ⊆ 𝔽_p^n` of dimension `m` admits an injective affine
parametrization `A : 𝔽_p^m →ᵃ 𝔽_p^n` mapping into `U`. -/
private theorem exists_affine_param_of_nonempty {n : ℕ}
    (U : AffineSubspace (ZMod p) (Fin n → ZMod p))
    (hne : (U : Set (Fin n → ZMod p)).Nonempty) :
    ∃ A : (Fin (Module.finrank (ZMod p) U.direction) → ZMod p) →ᵃ[ZMod p] (Fin n → ZMod p),
      Function.Injective A ∧ ∀ y, A y ∈ U := by
  rcases hne with ⟨x₀, hx₀⟩
  let b := Module.finBasis (ZMod p) U.direction
  let L : (Fin (Module.finrank (ZMod p) U.direction) → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) :=
    U.direction.subtype.comp b.equivFun.symm.toLinearMap
  let A : (Fin (Module.finrank (ZMod p) U.direction) → ZMod p) →ᵃ[ZMod p] (Fin n → ZMod p) :=
    { toFun := fun y ↦ x₀ + L y
      linear := L
      map_vadd' := fun y w ↦ by
        change x₀ + L (w + y) = L w + (x₀ + L y)
        rw [map_add]; abel }
  refine ⟨A, ?_, ?_⟩
  · intro y₁ y₂ h12
    have hL : L y₁ = L y₂ := add_left_cancel h12
    have hsub : b.equivFun.symm y₁ = b.equivFun.symm y₂ := Subtype.ext hL
    exact b.equivFun.symm.injective hsub
  · intro y
    have hm : (b.equivFun.symm y).1 +ᵥ x₀ ∈ U :=
      AffineSubspace.vadd_mem_of_mem_direction (b.equivFun.symm y).2 hx₀
    simpa [A, L, vadd_eq_add, add_comm] using hm

/-- Linear lower bound on `rank_3(P)` deduced from Proposition 3.10 and a fourth-power quadratic
correlation bound `((2 p - 1) / p^2)^n`. -/
private theorem linear_polyRank_of_pow_four_correlation {n : ℕ}
    {P : (Fin n → ZMod p) → UnitAddCircle}
    (hcorr : ∀ Q : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly 2 Q →
      ‖avgInner (phase ∘ P) (phase ∘ Q)‖ ^ 4 ≤ (((2 * p - 1 : ℕ) : ℝ) / ((p : ℝ) ^ 2)) ^ n) :
    let K : ℕ := 1 + ⌈((3 - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ)⌉₊
    let α : ℝ :=
      Real.log (((p : ℝ) ^ 2) / ((2 * p - 1 : ℕ) : ℝ)) / (4 * (K : ℝ) * Real.log (p : ℝ))
    0 < α ∧ α < 1 ∧ α * (n : ℝ) ≤ ((polyRank 3 P).toNat : ℝ) := by
  intro K α
  have hp_ge2 : 2 ≤ p := hp.out.two_le
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  have h2p_pos : (0 : ℝ) < ((2 * p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio_gt1 : (1 : ℝ) < ((p : ℝ) ^ 2) / ((2 * p - 1 : ℕ) : ℝ) := by
    rw [one_lt_div h2p_pos]
    have hnat : 2 * p - 1 < p ^ 2 := by
      have hsq : 2 * p ≤ p ^ 2 := by nlinarith
      omega
    exact_mod_cast hnat
  have hlog_ratio_pos : 0 < Real.log (((p : ℝ) ^ 2) / ((2 * p - 1 : ℕ) : ℝ)) :=
    Real.log_pos hratio_gt1
  have hK_ge1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_ge1
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_lt1 : α < 1 := by
    dsimp only [α]
    rw [div_lt_one (by positivity)]
    have hratio_lt : ((p : ℝ) ^ 2) / ((2 * p - 1 : ℕ) : ℝ) ≤ (p : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ ((2 * p - 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
      exact div_le_self (by positivity) h1
    have hlog_le : Real.log (((p : ℝ) ^ 2) / ((2 * p - 1 : ℕ) : ℝ)) ≤ 2 * Real.log (p : ℝ) := by
      calc
        Real.log (((p : ℝ) ^ 2) / ((2 * p - 1 : ℕ) : ℝ))
          ≤ Real.log ((p : ℝ) ^ 2) := Real.log_le_log (by positivity) hratio_lt
        _ = 2 * Real.log (p : ℝ) := by rw [Real.log_pow]; norm_num
    have hK_real : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge1
    nlinarith
  refine ⟨hα_pos, hα_lt1, ?_⟩
  set R : ℕ := (polyRank 3 P).toNat
  have hR_eq : polyRank 3 P = (R : ℕ∞) := (ENat.natCast_toNat (polyRank_ne_top (by omega) P)).symm
  rcases polyRank_implies_correlation (d := 3) (r := R) (by omega) P hR_eq with ⟨Q, hQ, hinv⟩
  have hinv' : ((p : ℝ) ^ (K * R))⁻¹ ≤ ‖avgInner (phase ∘ P) (phase ∘ Q)‖ := by
    rw [Real.rpow_neg (Nat.cast_nonneg p), Real.rpow_natCast] at hinv
    exact hinv
  have hpow4 : ((p : ℝ) ^ (4 * K * R))⁻¹ ≤ (((2 * p - 1 : ℕ) : ℝ) / ((p : ℝ) ^ 2)) ^ n := by
    have h1 : (((p : ℝ) ^ (K * R))⁻¹) ^ 4 ≤ ‖avgInner (phase ∘ P) (phase ∘ Q)‖ ^ 4 :=
      pow_le_pow_left₀ (by positivity) hinv' 4
    have h2 : (((p : ℝ) ^ (K * R))⁻¹) ^ 4 = ((p : ℝ) ^ (4 * K * R))⁻¹ := by
      rw [inv_pow, ← pow_mul]
      congr 2; ring
    rw [← h2]
    exact le_trans h1 (hcorr Q hQ)
  have hprod_le : (((p : ℝ) ^ 2) / ((2 * p - 1 : ℕ) : ℝ)) ^ n ≤ (p : ℝ) ^ (4 * K * R) := by
    have hpR_pos : (0 : ℝ) < (p : ℝ) ^ (4 * K * R) := by positivity
    have hinv_ratio : (((p : ℝ) ^ 2) / ((2 * p - 1 : ℕ) : ℝ)) ^ n =
        ((((2 * p - 1 : ℕ) : ℝ) / ((p : ℝ) ^ 2)) ^ n)⁻¹ := by
      rw [← inv_pow, inv_div]
    rw [hinv_ratio]
    have hpos_lhs : (0 : ℝ) < ((p : ℝ) ^ (4 * K * R))⁻¹ := inv_pos.mpr hpR_pos
    have hpos_rhs : (0 : ℝ) < (((2 * p - 1 : ℕ) : ℝ) / ((p : ℝ) ^ 2)) ^ n := by positivity
    have := inv_anti₀ hpos_lhs hpow4
    rwa [inv_inv] at this
  have hlog_ineq :
      (n : ℝ) * Real.log (((p : ℝ) ^ 2) / ((2 * p - 1 : ℕ) : ℝ)) ≤
        ((4 * K * R : ℕ) : ℝ) * Real.log (p : ℝ) := by
    have := Real.log_le_log (by positivity) hprod_le
    rwa [Real.log_pow, Real.log_pow] at this
  dsimp only [α]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hcast : ((4 * K * R : ℕ) : ℝ) * Real.log (p : ℝ) =
      (R : ℝ) * (4 * (K : ℝ) * Real.log (p : ℝ)) := by push_cast; ring
  linarith

private theorem magicLinearConst_pos : 0 < magicLinearConst p := by
  have hp_ge2 : 2 ≤ p := hp.out.two_le
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  have h2p_pos : (0 : ℝ) < ((2 * p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio_gt1 : (1 : ℝ) < ((p : ℝ) ^ 2) / ((2 * p - 1 : ℕ) : ℝ) := by
    rw [one_lt_div h2p_pos]
    have hnat : 2 * p - 1 < p ^ 2 := by
      have hsq : 2 * p ≤ p ^ 2 := by nlinarith
      omega
    exact_mod_cast hnat
  have hlog_ratio_pos : 0 < Real.log (((p : ℝ) ^ 2) / ((2 * p - 1 : ℕ) : ℝ)) :=
    Real.log_pos hratio_gt1
  dsimp only [magicLinearConst]
  positivity

private theorem stabilizerRank_linear_of_cubic_correlation_const
    (P : ∀ n : ℕ, (Fin n → ZMod p) → UnitAddCircle)
    (hdeg : ∀ n : ℕ, 1 ≤ n → nonclassicalDegree (P n) = 3)
    (hcorr : ∀ (n : ℕ) (Q : (Fin n → ZMod p) → UnitAddCircle), IsNonclassicalPoly 2 Q →
      ‖avgInner (phase ∘ P n) (phase ∘ Q)‖ ^ 4 ≤ (((2 * p - 1 : ℕ) : ℝ) / ((p : ℝ) ^ 2)) ^ n) :
    ∀ n : ℕ,
      magicLinearConst p * (n : ℝ) ≤ (stabilizerRank p n (phaseState p n (P n)) : ℝ) := by
  classical
  let K : ℕ := 1 + ⌈((3 - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ)⌉₊
  let α : ℝ :=
    Real.log (((p : ℝ) ^ 2) / ((2 * p - 1 : ℕ) : ℝ)) / (4 * (K : ℝ) * Real.log (p : ℝ))
  let c : ℝ := α / (4 * (p : ℝ) + 2)
  change ∀ n : ℕ, c * (n : ℝ) ≤ (stabilizerRank p n (phaseState p n (P n)) : ℝ)
  have h0 := linear_polyRank_of_pow_four_correlation (p := p) (n := 0) (P := P 0) (hcorr 0)
  have hα_pos : 0 < α := h0.1
  have hα_lt1 : α < 1 := h0.2.1
  intro n
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    set ψ : EuclideanSpace ℂ (Fin n → ZMod p) := phaseState p n (P n)
    set r : ℕ := stabilizerRank p n ψ
    have hψ_ne : ψ ≠ 0 := by
      intro h0'
      have hamp := congrFun (congrArg WithLp.ofLp h0') 0
      rw [phaseState_ofLp] at hamp
      have hne : (((Real.sqrt (p : ℝ)) ^ n : ℝ) : ℂ)⁻¹ * phase (P n 0) ≠ 0 :=
        mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr
          (pow_ne_zero n (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hp.out.pos)))))
          (phase_ne_zero _)
      exact hne hamp
    have hr_pos : 1 ≤ r := stabilizerRank_pos_of_ne_zero hψ_ne
    by_contra hlt
    push Not at hlt
    -- Show `2 * r ≤ n`
    have h2r_le_n : 2 * r ≤ n := by
      have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.two_le
      have h2r_real : (2 * r : ℝ) < (n : ℝ) := by
        have h1 : (2 : ℝ) * c < 1 := by
          dsimp only [c]
          rw [mul_div_assoc', div_lt_one (by positivity)]
          linarith
        have h2 : (2 : ℝ) * (r : ℝ) < (2 : ℝ) * c * (n : ℝ) := by nlinarith
        have h3 : (2 : ℝ) * c * (n : ℝ) < 1 * (n : ℝ) := by
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
          nlinarith
        linarith
      exact_mod_cast le_of_lt h2r_real
    -- Obtain minimal stabilizer decomposition and apply `stabilizerState_structure` to each term
    rcases exists_stabilizer_decomp (p := p) ψ with ⟨coeff, φ, hφ_stab, hdecomp⟩
    have hstruct : ∀ i : Fin r,
        ∃ (H : AffineSubspace (ZMod p) (Fin n → ZMod p))
          (γ : ℂ) (Q : H → ZMod (phaseMod p)),
          (H : Set (Fin n → ZMod p)).Nonempty ∧ ‖γ‖ = 1 ∧ IsQuadraticFormOn H Q ∧
          φ i = γ • (((Real.sqrt (p : ℝ)) ^ Module.finrank (ZMod p) H.direction : ℝ) : ℂ)⁻¹ •
            ∑ᶠ x : H, phase (ZMod.toAddCircle (Q x)) •
              Cslib.Quantum.ket (x : Fin n → ZMod p) := by
      intro i
      rcases stabilizerState_structure (hφ_stab i) with ⟨H, hHne, _, γ, Q, hγ, hQ, hrepr⟩
      exact ⟨H, γ, Q, hHne, hγ, hQ, hrepr⟩
    choose H γ Q hHne hγ hQ hφ_repr using hstruct
    -- Apply Claim 5.1 (`large_affine_subspace`) to `H`
    rcases large_affine_subspace H h2r_le_n with ⟨U, S, hUne, hdimU, hconstU⟩
    set m : ℕ := Module.finrank (ZMod p) U.direction
    have hm_le_n : m ≤ n := by
      have h1 := Submodule.finrank_le U.direction
      simpa [Module.finrank_pi, Fintype.card_fin] using h1
    set k : ℕ := n - m
    have hmk : m + k = n := Nat.add_sub_of_le hm_le_n
    have hk_le_2r : k ≤ 2 * r := by omega
    -- Parametrize `U` via injective affine map `A : 𝔽_p^m →ᵃ 𝔽_p^n`
    rcases exists_affine_param_of_nonempty U hUne with ⟨A, hA_inj, hA_mem⟩
    -- Restrict the decomposition to `U` to bound `fourierRank 3 (phase ∘ (P n ∘ A)) ≤ S.card ≤ r`
    have hfrank_le : fourierRank 3 (phase ∘ (P n ∘ A)) ≤ (r : ℕ∞) := by
      let eS : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
      let c' : Fin S.card → ℂ := fun j ↦
        let i : Fin r := (eS.symm j).1
        (((Real.sqrt (p : ℝ)) ^ n : ℝ) : ℂ) * coeff i * γ i *
          (((Real.sqrt (p : ℝ)) ^ Module.finrank (ZMod p) (H i).direction : ℝ) : ℂ)⁻¹
      let Q' : Fin S.card → (Fin m → ZMod p) → UnitAddCircle := fun j y ↦
        let i : Fin r := (eS.symm j).1
        have hyH : A y ∈ H i := (hconstU (A y) (hA_mem y) i).mpr (eS.symm j).2
        ZMod.toAddCircle (Q i ⟨A y, hyH⟩)
      have hQ'_deg : ∀ j : Fin S.card, IsNonclassicalPoly (3 - 1) (Q' j) := by
        intro j
        let i : Fin r := (eS.symm j).1
        have hAi : ∀ y, A y ∈ H i := fun y ↦ (hconstU (A y) (hA_mem y) i).mpr (eS.symm j).2
        exact isNonclassicalPoly_of_isQuadraticFormOn (hQ i) A hAi ZMod.toAddCircle
      have hscale_ne : (((Real.sqrt (p : ℝ)) ^ n : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr
          (pow_ne_zero n (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hp.out.pos)))
      have hrepr_A : ∀ y : Fin m → ZMod p,
          (phase ∘ (P n ∘ A)) y = ∑ j : Fin S.card, c' j * phase (Q' j y) := by
        intro y
        have hcoord := congrFun (congrArg WithLp.ofLp hdecomp) (A y)
        rw [phaseState_ofLp] at hcoord
        have hsum_ofLp : (∑ i : Fin r, coeff i • φ i).ofLp (A y) =
            ∑ i : Fin r, coeff i * (φ i).ofLp (A y) := by
          simp [WithLp.ofLp_sum, WithLp.ofLp_smul]
        rw [hsum_ofLp] at hcoord
        have hmul := congrArg (fun z : ℂ ↦ (((Real.sqrt (p : ℝ)) ^ n : ℝ) : ℂ) * z) hcoord
        dsimp only at hmul
        rw [← mul_assoc, mul_inv_cancel₀ hscale_ne, one_mul, Finset.mul_sum] at hmul
        have hfilt : ∑ i : Fin r, (((Real.sqrt (p : ℝ)) ^ n : ℝ) : ℂ) *
              (coeff i * (φ i).ofLp (A y)) =
            ∑ i ∈ S, (((Real.sqrt (p : ℝ)) ^ n : ℝ) : ℂ) * (coeff i * (φ i).ofLp (A y)) := by
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          intro i _ hiS
          have hnotH : A y ∉ H i := fun hm ↦ hiS ((hconstU (A y) (hA_mem y) i).mp hm)
          rw [hφ_repr i, affinePhaseSum_ofLp_notMem _ _ hnotH]
          simp
        rw [hfilt] at hmul
        simp only [Function.comp_apply, hmul]
        rw [← Finset.sum_attach S]
        refine (Fintype.sum_equiv eS.symm _ _ fun j ↦ ?_).symm
        let i : Fin r := (eS.symm j).1
        have hyH : A y ∈ H i := (hconstU (A y) (hA_mem y) i).mpr (eS.symm j).2
        have hφy : (φ i).ofLp (A y) =
            γ i * (((Real.sqrt (p : ℝ)) ^ Module.finrank (ZMod p) (H i).direction : ℝ) : ℂ)⁻¹ *
              phase (ZMod.toAddCircle (Q i ⟨A y, hyH⟩)) := by
          rw [hφ_repr i, affinePhaseSum_ofLp_mem _ _ hyH]
        dsimp only [c', Q']
        change (((Real.sqrt (p : ℝ)) ^ n : ℝ) : ℂ) * coeff i * γ i *
            (((Real.sqrt (p : ℝ)) ^ Module.finrank (ZMod p) (H i).direction : ℝ) : ℂ)⁻¹ *
            phase (ZMod.toAddCircle (Q i ⟨A y, hyH⟩)) =
          (((Real.sqrt (p : ℝ)) ^ n : ℝ) : ℂ) * (coeff i * (φ i).ofLp (A y))
        rw [hφy]
        ring
      have hle_S : fourierRank 3 (phase ∘ (P n ∘ A)) ≤ (S.card : ℕ∞) :=
        fourierRank_le_of_repr c' Q' hQ'_deg hrepr_A
      have hS_le_r : S.card ≤ r := by
        simpa using Finset.card_le_univ S
      exact le_trans hle_S (Nat.cast_le.mpr hS_le_r)
    -- Lower-bound `rank (P n)` via Step 3 and restrict via Lemma 3.11 + Lemma 3.13
    set R : ℕ := (polyRank 3 (P n)).toNat
    have hP_deg : nonclassicalDegree (P n) = ((3 : ℕ) : ℕ∞) := hdeg n hn1
    have hR_poly : polyRank 3 (P n) = (R : ℕ∞) :=
      (ENat.natCast_toNat (polyRank_ne_top (by omega) (P n))).symm
    have hR_rank : rank (P n) = (R : ℕ∞) := by rw [rank_eq_polyRank hP_deg, hR_poly]
    have hR_ge : α * (n : ℝ) ≤ (R : ℝ) :=
      (linear_polyRank_of_pow_four_correlation (p := p) (n := n) (P := P n) (hcorr n)).2.2
    have h2p1_bound : ((2 * p + 1 : ℕ) : ℝ) * (r : ℝ) < (1 / 2 : ℝ) * (α * (n : ℝ)) := by
      have hcoeff : ((2 * p + 1 : ℕ) : ℝ) * c = (1 / 2 : ℝ) * α := by
        dsimp only [c]
        have hden : (4 * (p : ℝ) + 2) ≠ 0 := by positivity
        push_cast
        field_simp [hden]
        ring
      have hpos_2p1 : (0 : ℝ) < ((2 * p + 1 : ℕ) : ℝ) := by positivity
      calc
        ((2 * p + 1 : ℕ) : ℝ) * (r : ℝ) < ((2 * p + 1 : ℕ) : ℝ) * (c * (n : ℝ)) :=
          mul_lt_mul_of_pos_left hlt hpos_2p1
        _ = (((2 * p + 1 : ℕ) : ℝ) * c) * (n : ℝ) := by ring
        _ = (1 / 2 : ℝ) * (α * (n : ℝ)) := by rw [hcoeff]; ring
    have hR_gt : p * k + 1 < R := by
      have hpk1_real : ((p * k + 1 : ℕ) : ℝ) ≤ ((2 * p + 1 : ℕ) : ℝ) * (r : ℝ) := by
        have hnat : p * k + 1 ≤ (2 * p + 1) * r := by nlinarith
        exact_mod_cast hnat
      have hstrict : ((p * k + 1 : ℕ) : ℝ) < (R : ℝ) := by
        have hαn_pos : 0 < α * (n : ℝ) := mul_pos hα_pos (Nat.cast_pos.mpr hn1)
        linarith
      exact_mod_cast hstrict
    rcases restrict_poly_subspace hmk (by omega) hP_deg hR_rank A hA_inj hR_gt with
      ⟨hPA_deg, hPA_rank⟩
    rw [rank_eq_polyRank hPA_deg] at hPA_rank
    have hchain : ((R - p * k : ℕ) : ℕ∞) ≤ (r : ℕ∞) :=
      le_trans hPA_rank (le_trans (polyRank_le_fourierRank (P n ∘ A)) hfrank_le)
    have hnat_bound : R ≤ p * k + r := by
      have := Nat.cast_le.mp hchain
      omega
    have hR_le_2p1 : (R : ℝ) ≤ ((2 * p + 1 : ℕ) : ℝ) * (r : ℝ) := by
      have hnat : R ≤ (2 * p + 1) * r := by nlinarith
      exact_mod_cast hnat
    have hαn_pos : 0 < α * (n : ℝ) := mul_pos hα_pos (Nat.cast_pos.mpr hn1)
    linarith

/-- Unified linear stabilizer-rank lower bound engine (Section 5): if a family of phase polynomials
`P n : 𝔽_p^n → 𝕋` has exact degree `3` for `n ≥ 1` and fourth-power quadratic correlation bounded
by `((2 p - 1) / p^2)^n`, then `χ(|ψ_{P_n}⟩) ≥ c_p n` for all `n : ℕ` with an explicit `c_p > 0`.
-/
theorem stabilizerRank_linear_of_cubic_correlation
    (P : ∀ n : ℕ, (Fin n → ZMod p) → UnitAddCircle)
    (hdeg : ∀ n : ℕ, 1 ≤ n → nonclassicalDegree (P n) = 3)
    (hcorr : ∀ (n : ℕ) (Q : (Fin n → ZMod p) → UnitAddCircle), IsNonclassicalPoly 2 Q →
      ‖avgInner (phase ∘ P n) (phase ∘ Q)‖ ^ 4 ≤ (((2 * p - 1 : ℕ) : ℝ) / ((p : ℝ) ^ 2)) ^ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * (n : ℝ) ≤ (stabilizerRank p n (phaseState p n (P n)) : ℝ) :=
  ⟨magicLinearConst p, magicLinearConst_pos,
    stabilizerRank_linear_of_cubic_correlation_const P hdeg hcorr⟩

end MainTheoremEngine

/-! ### Theorem 1.1 (`thm:main`) for All Primes `p` -/

section MainTheorem

/-- Theorem 1.1 (`thm:main`, `p = 2`): the `n`-qubit magic state `|T⟩^{⊗ n}` has linear Pauli
stabilizer rank `χ(|T⟩^{⊗ n}) ≥ c n` (`c > 0`). -/
theorem main_theorem_p2 :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * (n : ℝ) ≤ (stabilizerRank 2 n (magicState2 n) : ℝ) := by
  simp_rw [magicState2_eq]
  exact stabilizerRank_linear_of_cubic_correlation (p := 2) magicPoly2
    (fun _ hn ↦ nonclassicalDegree_magicPoly2 hn)
    (fun _ _ hQ ↦ by
      have h := correlation_magicPoly2_pow_four hQ
      have hrat : ((2 * 2 - 1 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) ^ 2) = (3 : ℝ) / 4 := by norm_num
      rwa [hrat])

/-- Theorem 1.1 (`thm:main`, `p = 2`, Clifford-circuit stabilizer rank): the `n`-qubit magic state
`|T⟩^{⊗ n}` has linear Clifford-circuit stabilizer rank `χ_Clifford(|T⟩^{⊗ n}) ≥ c n` (`c > 0`). -/
theorem main_theorem_p2_clifford :
    ∃ c : ℝ, 0 < c ∧
      ∀ n : ℕ, c * (n : ℝ) ≤ (qubitCliffordStabilizerRank n (magicState2 n) : ℝ) := by
  rcases main_theorem_p2 with ⟨c, hc, hbound⟩
  refine ⟨c, hc, fun n ↦ le_trans (hbound n) ?_⟩
  exact_mod_cast stabilizerRank_le_qubitCliffordStabilizerRank (magicState2 n)

/-- Theorem 1.1 (`thm:main`, `p = 3`): the `n`-qutrit magic state `|ψ_U⟩^{⊗ n}` has linear
stabilizer rank `χ(|ψ_U⟩^{⊗ n}) ≥ c n` (`c > 0`). -/
theorem main_theorem_p3 :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * (n : ℝ) ≤ (stabilizerRank 3 n (magicState3 n) : ℝ) := by
  simp_rw [magicState3_eq]
  exact stabilizerRank_linear_of_cubic_correlation (p := 3) magicPoly3
    (fun _ hn ↦ nonclassicalDegree_magicPoly3 hn)
    (fun _ _ hQ ↦ by
      have h := correlation_magicPoly3_pow_four hQ
      have hrat : ((2 * 3 - 1 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) ^ 2) = (5 : ℝ) / 9 := by norm_num
      rwa [hrat])

/-- Theorem 1.1 (`thm:main`, `p > 3`): for every prime `p > 3`, there exists `c > 0` depending only
on `p` such that for every univariate cubic `P₁ ∈ 𝔽_p[X]` (`P₁.natDegree = 3`), the `n`-qudit
magic state `|ψ_U⟩^{⊗ n}` has stabilizer rank `χ(|ψ_U⟩^{⊗ n}) ≥ c n`. -/
theorem main_theorem_p_gt_3 {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ (P₁ : Polynomial (ZMod p)), P₁.natDegree = 3 →
      ∀ n : ℕ, c * (n : ℝ) ≤ (stabilizerRank p n (magicStateOdd p n P₁) : ℝ) := by
  refine ⟨magicLinearConst p, magicLinearConst_pos, fun P₁ hdeg3 ↦ ?_⟩
  simp_rw [magicStateOdd_eq]
  exact stabilizerRank_linear_of_cubic_correlation_const
    (fun n ↦ magicPolyOdd p n P₁)
    (fun _ hn ↦ nonclassicalDegree_magicPolyOdd hp3 hn hdeg3)
    (fun _ _ hQ ↦ correlation_magicPolyOdd_pow_four hp3 hdeg3 hQ)

/-- Theorem 1.1 (`thm:main`, unified over all primes `p`): for every prime `p`, there exists `c > 0`
depending only on `p` such that the `n`-qudit magic state `|ψ_U⟩^{⊗ n}` has linear stabilizer rank
`χ(|ψ_U⟩^{⊗ n}) ≥ c n` for every `n : ℕ` (the qubit `|T⟩^{⊗ n}` state for `p = 2`, the qutrit
magic state for `p = 3`, and `magicStateOdd p n P₁` for every cubic `P₁ ∈ 𝔽_p[X]` when `p > 3`). -/
theorem main_theorem (p : ℕ) [Fact p.Prime] :
    ∃ c : ℝ, 0 < c ∧
      (p = 2 → ∀ n : ℕ, c * (n : ℝ) ≤ (stabilizerRank 2 n (magicState2 n) : ℝ)) ∧
      (p = 3 → ∀ n : ℕ, c * (n : ℝ) ≤ (stabilizerRank 3 n (magicState3 n) : ℝ)) ∧
      (3 < p → ∀ (P₁ : Polynomial (ZMod p)), P₁.natDegree = 3 →
        ∀ n : ℕ, c * (n : ℝ) ≤ (stabilizerRank p n (magicStateOdd p n P₁) : ℝ)) := by
  refine ⟨magicLinearConst p, magicLinearConst_pos, ?_, ?_, ?_⟩
  · rintro rfl
    simp_rw [magicState2_eq]
    exact stabilizerRank_linear_of_cubic_correlation_const (p := 2) magicPoly2
      (fun _ hn ↦ nonclassicalDegree_magicPoly2 hn)
      (fun _ _ hQ ↦ by
        have h := correlation_magicPoly2_pow_four hQ
        have hrat : ((2 * 2 - 1 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) ^ 2) = (3 : ℝ) / 4 := by norm_num
        rwa [hrat])
  · rintro rfl
    simp_rw [magicState3_eq]
    exact stabilizerRank_linear_of_cubic_correlation_const (p := 3) magicPoly3
      (fun _ hn ↦ nonclassicalDegree_magicPoly3 hn)
      (fun _ _ hQ ↦ by
        have h := correlation_magicPoly3_pow_four hQ
        have hrat : ((2 * 3 - 1 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) ^ 2) = (5 : ℝ) / 9 := by norm_num
        rwa [hrat])
  · intro hp3 P₁ hdeg3
    simp_rw [magicStateOdd_eq]
    exact stabilizerRank_linear_of_cubic_correlation_const
      (fun n ↦ magicPolyOdd p n P₁)
      (fun _ hn ↦ nonclassicalDegree_magicPolyOdd hp3 hn hdeg3)
      (fun _ _ hQ ↦ correlation_magicPolyOdd_pow_four hp3 hdeg3 hQ)

end MainTheorem

/-! ### Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Non-degenerate witness on `n = 2` qubits: the entangled Bell-phase state
`CNOT_{0, 1} S_0 H_0 |00⟩ = (|00⟩ + i |11⟩) / √2` is both a Clifford-circuit stabilizer state and
a Pauli stabilizer state, with strictly non-basis support (`φ(00) ≠ 0` and `φ(11) ≠ 0`). -/
theorem witness_entangled_qubit_stabilizer :
    ∃ φ : EuclideanSpace ℂ (Fin 2 → ZMod 2),
      IsQubitCliffordStabilizerState 2 φ ∧
      IsStabilizerState 2 2 φ ∧
      φ.ofLp 0 ≠ 0 ∧
      φ.ofLp (fun _ ↦ 1) ≠ 0 := by
  let φ := qubitCNOT 2 0 1 (qubitPhaseS 2 0 (qubitHadamard 2 0 (Cslib.Quantum.ket 0)))
  have hcl : IsQubitCliffordStabilizerState 2 φ :=
    .cnot 0 1 (by decide) (.phaseS 0 (.hadamard 0 .zero))
  have hsqrt_ne : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
  refine ⟨φ, hcl, isStabilizerState_of_isQubitCliffordStabilizerState hcl, ?_, ?_⟩
  · simp only [φ, qubitCNOT_ofLp, qubitPhaseS_ofLp, qubitHadamard_ofLp, Cslib.Quantum.ket_apply]
    have hupd : Function.update (0 : Fin 2 → ZMod 2) 1
        ((0 : Fin 2 → ZMod 2) 1 + (0 : Fin 2 → ZMod 2) 0) = 0 := by
      ext i; fin_cases i <;> decide
    have h00 : Function.update (0 : Fin 2 → ZMod 2) 0 0 = 0 := by
      ext i; fin_cases i <;> decide
    have h01 : Function.update (0 : Fin 2 → ZMod 2) 0 1 ≠ 0 := by
      intro h; have := congrFun h 0; simp at this
    rw [hupd, h00]
    simp only [Pi.zero_apply, h01, ↓reduceIte, ZMod.val_zero, Nat.cast_zero, map_zero, phase_zero,
      one_mul, add_zero, mul_one]
    exact hsqrt_ne
  · simp only [φ, qubitCNOT_ofLp, qubitPhaseS_ofLp, qubitHadamard_ofLp, Cslib.Quantum.ket_apply]
    have h10 : Function.update (Function.update (fun _ : Fin 2 ↦ (1 : ZMod 2)) 1 (1 + 1)) 0 0 =
        0 := by
      ext i; fin_cases i <;> decide
    have h11 : Function.update (Function.update (fun _ : Fin 2 ↦ (1 : ZMod 2)) 1 (1 + 1)) 0 1 ≠
        0 := by
      intro h; have := congrFun h 0; simp at this
    have hu0 : (Function.update (fun _ : Fin 2 ↦ (1 : ZMod 2)) 1 (1 + 1)) 0 = 1 := by decide
    simp only [h10, h11, hu0, ↓reduceIte, mul_zero, add_zero, mul_one]
    exact mul_ne_zero (phase_ne_zero _) hsqrt_ne

/-- Non-degenerate witness on `p = 2, 3, 5` with `n = 2` qudits: the magic polynomials are genuine
degree-`3` non-classical polynomials, and the corresponding magic states have positive stabilizer
rank. -/
theorem witness_magic_states_n2 :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    nonclassicalDegree (magicPoly2 2) = 3 ∧
    nonclassicalDegree (magicPoly3 2) = 3 ∧
    nonclassicalDegree (magicPolyOdd 5 2 (Polynomial.X ^ 3)) = 3 ∧
    1 ≤ stabilizerRank 2 2 (magicState2 2) ∧
    1 ≤ stabilizerRank 3 2 (magicState3 2) ∧
    1 ≤ stabilizerRank 5 2 (magicStateOdd 5 2 (Polynomial.X ^ 3)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hne : ∀ (p : ℕ) [hp : Fact p.Prime] (P : (Fin 2 → ZMod p) → UnitAddCircle),
      phaseState p 2 P ≠ 0 := by
    intro p hp P h0
    have hamp := congrFun (congrArg WithLp.ofLp h0) 0
    rw [phaseState_ofLp] at hamp
    exact mul_ne_zero
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr
        (pow_ne_zero 2 (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hp.out.pos)))))
      (phase_ne_zero _) hamp
  rw [magicState2_eq, magicState3_eq, magicStateOdd_eq]
  refine ⟨nonclassicalDegree_magicPoly2 (by decide),
    nonclassicalDegree_magicPoly3 (by decide),
    nonclassicalDegree_magicPolyOdd (p := 5) (by decide) (by decide) (by simp),
    stabilizerRank_pos_of_ne_zero (hne 2 (magicPoly2 2)),
    stabilizerRank_pos_of_ne_zero (hne 3 (magicPoly3 2)),
    stabilizerRank_pos_of_ne_zero (hne 5 (magicPolyOdd 5 2 (Polynomial.X ^ 3)))⟩

/-- Non-degenerate witness for the Section 6 generalized Williams theorem at `n = 4, d = 3`:
`1 < (classicalFourierRank 3 (phase ∘ andPoly 4)).toNat`. -/
theorem witness_williams_and_n4_d3 :
    classicalFourierRank 3 (phase ∘ andPoly 4) ≠ ⊤ ∧
      1 < (classicalFourierRank 3 (phase ∘ andPoly 4)).toNat := by
  rcases williams_and_classicalFourierRank (n := 4) (d := 3) (by decide) with ⟨hne, hle⟩
  refine ⟨hne, ?_⟩
  have h2 : (2 : ℝ) ≤ ((classicalFourierRank 3 (phase ∘ andPoly 4)).toNat : ℝ) := by
    have : ((4 : ℕ) : ℝ) / ((3 - 1 : ℕ) : ℝ) = 2 := by norm_num
    rwa [this] at hle
  have h2nat : 2 ≤ (classicalFourierRank 3 (phase ∘ andPoly 4)).toNat := by exact_mod_cast h2
  omega

end NonVacuityWitnesses

end Papers.arxiv_2107_10551

end
