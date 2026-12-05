module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grahame Erskine, Terry Griggs, Jozef Širáň,
   "Fragments in symmetric configurations with block size 3", arXiv:2108.06795,
   https://arxiv.org/abs/2108.06795. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06795.Counting

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Orbit Structure and Difference Representation of Cyclic Configurations

Formalization in Lean under standard Lean axioms of cyclic symmetric configurations $v_3$,
single-orbit transitivity on points and lines, representation via cyclic difference triples over
`ZMod v`, and exact arithmetic criteria for partial linearity and connectivity from Section 4
(``) of Erskine, Griggs, and Širáň, *"Fragments in symmetric configurations with
block size 3"* (`arXiv:2108.06795v1`, `arXiv:2108.06795`).

## Main declarations

- `Papers.arxiv_2108_06795.IsCyclicConfig`, `Papers.arxiv_2108_06795.isCyclicConfig_def`,
  `Papers.arxiv_2108_06795.isCyclicConfig_iff`,
  `Papers.arxiv_2108_06795.IsCyclicConfig.isConnectedSymmetricConfig`,
  `Papers.arxiv_2108_06795.Iso.isCyclicConfig_iff`:
  cyclic connected symmetric configurations $v_3$ admitting a collineation of order `v`, with
  invariance under incidence isomorphism.
- `Papers.arxiv_2108_06795.cyclic_point_orbit_transitive`,
  `Papers.arxiv_2108_06795.cyclic_line_orbit_transitive`,
  `Papers.arxiv_2108_06795.exists_iso_cyclicLine`:
  single-orbit transitivity on points and lines for any cyclic $v_3$ and isomorphism with a cyclic
  difference configuration `(ZMod v, Configuration.CyclicLine v {0, a, a + b})`.
- `Papers.arxiv_2108_06795.cyclicDiffConfig_partialLinear_iff`,
  `Papers.arxiv_2108_06795.cyclicDiffConfig_connected_iff`,
  `Papers.arxiv_2108_06795.cyclicDiffConfig_valid`:
  exact arithmetic characterizations of when a cyclically ordered triple $\langle a, b, c \rangle$
  with $a + b + c = v$ generates a partial linear `3`-symmetric configuration and when it is
  connected (`Nat.gcd a (Nat.gcd b c) = 1`).

## Source correspondence

- `Fragments.tex`:
  - Section `` (line 198): cyclic symmetric configurations $v_3$, single-orbit
    starter block `{0, a, a + b}` under $i \mapsto i + 1 \pmod v$, cyclically ordered triple
    $\langle a, b, c \rangle$ with $a + b + c = v$, partial-linearity conditions
    $1 \leq a, b, c \leq v - 3$, pairwise distinctness, $a, b, c \neq v / 2$, and connectivity
    criterion $\gcd(a, b, c) = 1$.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2108_06795

section CyclicDefinitionsAndOrbits

/-- A configuration `(P, L)` is a *cyclic symmetric configuration* (`v_3`) if it is a connected
symmetric configuration of block size `3` admitting a collineation of order `Fintype.card P`. -/
def IsCyclicConfig (P L : Type*) [Membership P L] [Fintype P] : Prop :=
  IsConnectedSymmetricConfig P L ∧
    ∃ σ : Configuration.Collineation P L, orderOf σ = Fintype.card P

/-- Definitional unfolding of `IsCyclicConfig`. -/
lemma isCyclicConfig_def (P L : Type*) [Membership P L] [Fintype P] :
    IsCyclicConfig P L = (IsConnectedSymmetricConfig P L ∧
      ∃ σ : Configuration.Collineation P L, orderOf σ = Fintype.card P) := by rfl

/-- Explicit characterization of `IsCyclicConfig`. -/
@[simp, grind =] lemma isCyclicConfig_iff {P L : Type*} [Membership P L] [Fintype P] :
    IsCyclicConfig P L ↔ IsConnectedSymmetricConfig P L ∧
      ∃ σ : Configuration.Collineation P L, orderOf σ = Fintype.card P := by rfl

/-- Underlying connected symmetric configuration property of a cyclic configuration. -/
lemma IsCyclicConfig.isConnectedSymmetricConfig {P L : Type*} [Membership P L]
    [Fintype P] (h : IsCyclicConfig P L) :
    IsConnectedSymmetricConfig P L := h.1

private def collineationConj {P L P₂ L₂ : Type*} [Membership P L] [Membership P₂ L₂]
    (e : Configuration.Iso P L P₂ L₂) :
    Configuration.Collineation P L ≃* Configuration.Collineation P₂ L₂ where
  toFun σ := ⟨(e.symm.trans σ.toIso).trans e⟩
  invFun τ := ⟨(e.trans τ.toIso).trans e.symm⟩
  left_inv σ := by ext x <;> simp
  right_inv τ := by ext x <;> simp
  map_mul' f g := by ext x <;> simp

/-- Being a cyclic configuration is invariant under incidence isomorphism. -/
lemma Iso.isCyclicConfig_iff {P L P₂ L₂ : Type*} [Membership P L] [Membership P₂ L₂]
    [Fintype P] [Fintype P₂]
    (e : Configuration.Iso P L P₂ L₂) :
    IsCyclicConfig P L ↔ IsCyclicConfig P₂ L₂ := by
  rw [isCyclicConfig_def, isCyclicConfig_def, Iso.isConnectedSymmetricConfig_iff e]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨σ, hord⟩
    refine ⟨collineationConj e σ, ?_⟩
    rw [MulEquiv.orderOf_eq, hord, Fintype.card_congr e.pointEquiv]
  · rintro ⟨τ, hord⟩
    refine ⟨(collineationConj e).symm τ, ?_⟩
    rw [MulEquiv.orderOf_eq, hord, Fintype.card_congr e.pointEquiv]

@[simp] private lemma collineation_pow_pointEquiv {P L : Type*} [Membership P L]
    (σ : Configuration.Collineation P L) (k : ℕ) :
    (σ ^ k).pointEquiv = σ.pointEquiv ^ k :=
  map_pow Configuration.Collineation.pointPermHom σ k

@[simp] private lemma collineation_pow_lineEquiv {P L : Type*} [Membership P L]
    (σ : Configuration.Collineation P L) (k : ℕ) :
    (σ ^ k).lineEquiv = σ.lineEquiv ^ k :=
  map_pow Configuration.Collineation.linePermHom σ k

private lemma exists_pos_pow_apply_eq {α : Type*} [Finite α] (π : Equiv.Perm α) (x : α) :
    ∃ k : ℕ, 0 < k ∧ (π ^ k) x = x := by
  obtain ⟨_⟩ := nonempty_fintype α
  exact ⟨orderOf π, orderOf_pos π, by simp [pow_orderOf_eq_one]⟩

private noncomputable def permPeriod {α : Type*} [Finite α] (π : Equiv.Perm α) (x : α) : ℕ :=
  @Nat.find (fun k ↦ 0 < k ∧ (π ^ k) x = x) (Classical.decPred _)
    (exists_pos_pow_apply_eq π x)

private lemma permPeriod_pos {α : Type*} [Finite α] (π : Equiv.Perm α) (x : α) :
    0 < permPeriod π x :=
  (@Nat.find_spec (fun k ↦ 0 < k ∧ (π ^ k) x = x) (Classical.decPred _)
    (exists_pos_pow_apply_eq π x)).1

private lemma permPeriod_ne_zero {α : Type*} [Finite α] (π : Equiv.Perm α) (x : α) :
    permPeriod π x ≠ 0 :=
  (permPeriod_pos π x).ne'

private lemma pow_permPeriod_apply {α : Type*} [Finite α] (π : Equiv.Perm α) (x : α) :
    (π ^ permPeriod π x) x = x :=
  (@Nat.find_spec (fun k ↦ 0 < k ∧ (π ^ k) x = x) (Classical.decPred _)
    (exists_pos_pow_apply_eq π x)).2

private lemma pow_mul_permPeriod_apply {α : Type*} [Finite α] (π : Equiv.Perm α) (x : α)
    (q : ℕ) : (π ^ (permPeriod π x * q)) x = x := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, add_comm, pow_add, Equiv.Perm.mul_apply, ih, pow_permPeriod_apply]

private lemma pow_apply_eq_self_iff {α : Type*} [Finite α] (π : Equiv.Perm α) (x : α) (m : ℕ) :
    (π ^ m) x = x ↔ permPeriod π x ∣ m := by
  constructor
  · intro hm
    have hdiv : permPeriod π x * (m / permPeriod π x) + m % permPeriod π x = m :=
      Nat.div_add_mod m (permPeriod π x)
    have hrem : (π ^ (m % permPeriod π x)) x = x := by
      have h1 : (π ^ m) x = (π ^ (m % permPeriod π x))
          ((π ^ (permPeriod π x * (m / permPeriod π x))) x) := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, hdiv]
      rw [pow_mul_permPeriod_apply, hm] at h1
      exact h1.symm
    by_contra hdvd
    have hpos : 0 < m % permPeriod π x :=
      Nat.pos_of_ne_zero (fun h ↦ hdvd (Nat.dvd_of_mod_eq_zero h))
    exact @Nat.find_min (fun k ↦ 0 < k ∧ (π ^ k) x = x) (Classical.decPred _)
      (exists_pos_pow_apply_eq π x) (m % permPeriod π x)
      (Nat.mod_lt m (permPeriod_pos π x)) ⟨hpos, hrem⟩
  · rintro ⟨q, rfl⟩
    exact pow_mul_permPeriod_apply π x q

private lemma permPeriod_dvd_orderOf {α : Type*} [Finite α] (π : Equiv.Perm α) (x : α) :
    permPeriod π x ∣ orderOf π :=
  (pow_apply_eq_self_iff π x (orderOf π)).mp (by simp [pow_orderOf_eq_one])

private noncomputable def permOrbitFinset {α : Type*} [Finite α] [DecidableEq α]
    (π : Equiv.Perm α) (x : α) : Finset α :=
  (Finset.range (permPeriod π x)).image fun k ↦ (π ^ k) x

private lemma mem_permOrbitFinset {α : Type*} [Finite α] [DecidableEq α]
    (π : Equiv.Perm α) (x y : α) :
    y ∈ permOrbitFinset π x ↔ ∃ k : ℕ, (π ^ k) x = y := by
  rw [permOrbitFinset, Finset.mem_image]
  refine ⟨fun ⟨k, _, h⟩ ↦ ⟨k, h⟩, fun ⟨k, h⟩ ↦ ?_⟩
  set d := permPeriod π x
  refine ⟨k % d, Finset.mem_range.mpr (Nat.mod_lt k (permPeriod_pos π x)), ?_⟩
  have hdiv : d * (k / d) + k % d = k := Nat.div_add_mod k d
  conv_rhs => rw [← h, ← hdiv, add_comm, pow_add, Equiv.Perm.mul_apply, pow_mul_permPeriod_apply]

private lemma self_mem_permOrbitFinset {α : Type*} [Finite α] [DecidableEq α]
    (π : Equiv.Perm α) (x : α) : x ∈ permOrbitFinset π x :=
  (mem_permOrbitFinset π x x).mpr ⟨0, rfl⟩

private lemma card_permOrbitFinset {α : Type*} [Finite α] [DecidableEq α]
    (π : Equiv.Perm α) (x : α) :
    (permOrbitFinset π x).card = permPeriod π x := by
  rw [permOrbitFinset, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  rw [Finset.coe_range, Set.mem_Iio] at hi hj
  have hstep : ∀ {a b : ℕ}, a < permPeriod π x → b < permPeriod π x →
      (π ^ a) x = (π ^ b) x → a ≤ b → a = b := fun {a b} _ _ hab hle ↦ by
    have h1 : (π ^ a) ((π ^ (b - a)) x) = (π ^ a) x := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hle, hab]
    have hdvd : permPeriod π x ∣ b - a :=
      (pow_apply_eq_self_iff π x (b - a)).mp ((π ^ a).injective h1)
    have hz : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega
  rcases le_total i j with hle | hle
  · exact hstep hi hj hij hle
  · exact (hstep hj hi hij.symm hle).symm

private lemma permPeriod_eq_of_mem {α : Type*} [Finite α] [DecidableEq α]
    (π : Equiv.Perm α) {x y : α} (hy : y ∈ permOrbitFinset π x) :
    permPeriod π y = permPeriod π x := by
  obtain ⟨k, rfl⟩ := (mem_permOrbitFinset π x y).mp hy
  have hiff : ∀ m : ℕ, (π ^ m) ((π ^ k) x) = (π ^ k) x ↔ (π ^ m) x = x := fun m ↦ by
    have hcomm : (π ^ m) ((π ^ k) x) = (π ^ k) ((π ^ m) x) := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply]
    rw [hcomm]
    exact (π ^ k).injective.eq_iff
  exact Nat.dvd_antisymm
    ((pow_apply_eq_self_iff π ((π ^ k) x) _).mp ((hiff _).mpr (pow_permPeriod_apply π x)))
    ((pow_apply_eq_self_iff π x _).mp ((hiff _).mp (pow_permPeriod_apply π _)))

private lemma permOrbitFinset_eq_of_mem {α : Type*} [Finite α] [DecidableEq α]
    (π : Equiv.Perm α) {x y : α} (hy : y ∈ permOrbitFinset π x) :
    permOrbitFinset π y = permOrbitFinset π x := by
  obtain ⟨_⟩ := nonempty_fintype α
  obtain ⟨k, rfl⟩ := (mem_permOrbitFinset π x y).mp hy
  ext z
  rw [mem_permOrbitFinset, mem_permOrbitFinset]
  refine ⟨fun ⟨m, h⟩ ↦ ⟨m + k, by rw [pow_add, Equiv.Perm.mul_apply, h]⟩, fun ⟨m, h⟩ ↦ ?_⟩
  have hle : k ≤ (k + 1) * orderOf π := by have := orderOf_pos π; nlinarith
  have hsum : (k + 1) * orderOf π - k + k = (k + 1) * orderOf π := Nat.sub_add_cancel hle
  have hcancel : (π ^ ((k + 1) * orderOf π - k)) ((π ^ k) x) = x := by
    rw [← Equiv.Perm.mul_apply, ← pow_add, hsum, pow_mul', pow_orderOf_eq_one, one_pow,
      Equiv.Perm.one_apply]
  refine ⟨m + ((k + 1) * orderOf π - k), ?_⟩
  rw [pow_add, Equiv.Perm.mul_apply, hcancel, h]

private lemma lcm_permPeriod_eq_orderOf {α : Type*} [Fintype α] (π : Equiv.Perm α) :
    (Finset.univ : Finset α).lcm (permPeriod π) = orderOf π := by
  refine Nat.dvd_antisymm (Finset.lcm_dvd fun x _ ↦ permPeriod_dvd_orderOf π x) ?_
  refine orderOf_dvd_of_pow_eq_one (Equiv.Perm.ext fun x ↦ ?_)
  rw [Equiv.Perm.one_apply, pow_apply_eq_self_iff]
  exact Finset.dvd_lcm (Finset.mem_univ x)

private lemma exists_mem_factorization_eq_lcm {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℕ) (hf : ∀ x : α, f x ≠ 0) (q : ℕ) :
    ∃ x : α, (f x).factorization q = ((Finset.univ : Finset α).lcm f).factorization q := by
  set L := (Finset.univ : Finset α).lcm f
  have hL : L ≠ 0 := fun h0 ↦ by
    obtain ⟨y, _, hy⟩ := Finset.lcm_eq_zero_iff.mp h0
    exact hf y hy
  have hle_all : ∀ x : α, (f x).factorization q ≤ L.factorization q := fun x ↦
    ((Nat.factorization_le_iff_dvd (hf x) hL).mpr (Finset.dvd_lcm (Finset.mem_univ x))) q
  by_cases hq0 : L.factorization q = 0
  · obtain ⟨x₀⟩ := ‹Nonempty α›
    have h0 := hle_all x₀
    rw [hq0] at h0
    exact ⟨x₀, (Nat.eq_zero_of_le_zero h0).trans hq0.symm⟩
  · by_contra hno
    push Not at hno
    have hlt : ∀ x : α, (f x).factorization q ≤ L.factorization q - 1 := fun x ↦ by
      have := hle_all x; have := hno x; omega
    have hlcm_le : ∀ s : Finset α, (s.lcm f).factorization q ≤ L.factorization q - 1 := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s _ ih =>
        have hs_ne : s.lcm f ≠ 0 := fun h0 ↦ by
          obtain ⟨y, _, hy⟩ := Finset.lcm_eq_zero_iff.mp h0
          exact hf y hy
        rw [Finset.lcm_insert, lcm_eq_nat_lcm, Nat.factorization_lcm (hf a) hs_ne]
        exact max_le (hlt a) ih
    have hcontra := hlcm_le Finset.univ
    have hle_self : L.factorization q ≤ L.factorization q - 1 := hcontra
    omega

private lemma orderOf_pointEquiv_eq {P L : Type*} [Membership P L] [Finite P] [Finite L]
    [Configuration.PartialLinear P L] [Configuration.IsSymmetricConfig P L 3]
    (σ : Configuration.Collineation P L) :
    orderOf σ.pointEquiv = orderOf σ := by
  classical
  obtain ⟨_⟩ := nonempty_fintype P
  obtain ⟨_⟩ := nonempty_fintype L
  refine Nat.dvd_antisymm (orderOf_map_dvd Configuration.Collineation.pointPermHom σ)
    (orderOf_dvd_of_pow_eq_one ?_)
  set n := orderOf σ.pointEquiv
  have hp : (σ ^ n).pointEquiv = 1 := by
    rw [collineation_pow_pointEquiv]; exact pow_orderOf_eq_one σ.pointEquiv
  have hl : (σ ^ n).lineEquiv = 1 := by
    ext l
    rw [Equiv.Perm.one_apply]
    have hcard : (Finset.univ.filter fun p : P ↦ p ∈ l).card = 3 := by
      simpa [Configuration.pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype] using
        Configuration.IsLineRegular.pointCount_eq (P := P) (k := 3) l
    obtain ⟨p₁, hp₁, p₂, hp₂, hpne⟩ := Finset.one_lt_card.mp (by omega :
      1 < (Finset.univ.filter fun p : P ↦ p ∈ l).card)
    rw [Finset.mem_filter] at hp₁ hp₂
    have h1' : p₁ ∈ (σ ^ n).lineEquiv l := by
      have hfix : (σ ^ n).pointEquiv p₁ = p₁ := by rw [hp, Equiv.Perm.one_apply]
      rw [← hfix, Configuration.Collineation.mem_iff]; exact hp₁.2
    have h2' : p₂ ∈ (σ ^ n).lineEquiv l := by
      have hfix : (σ ^ n).pointEquiv p₂ = p₂ := by rw [hp, Equiv.Perm.one_apply]
      rw [← hfix, Configuration.Collineation.mem_iff]; exact hp₂.2
    exact (Configuration.PartialLinear.eq_of_ne_point hpne hp₁.2 hp₂.2 h1' h2').symm
  exact Configuration.Collineation.ext hp hl

private lemma orderOf_lineEquiv_eq {P L : Type*} [Membership P L] [Finite P] [Finite L]
    [Configuration.PartialLinear P L] [Configuration.IsSymmetricConfig P L 3]
    (σ : Configuration.Collineation P L) :
    orderOf σ.lineEquiv = orderOf σ := by
  classical
  obtain ⟨_⟩ := nonempty_fintype P
  obtain ⟨_⟩ := nonempty_fintype L
  refine Nat.dvd_antisymm (orderOf_map_dvd Configuration.Collineation.linePermHom σ)
    (orderOf_dvd_of_pow_eq_one ?_)
  set n := orderOf σ.lineEquiv
  have hl : (σ ^ n).lineEquiv = 1 := by
    rw [collineation_pow_lineEquiv]; exact pow_orderOf_eq_one σ.lineEquiv
  have hp : (σ ^ n).pointEquiv = 1 := by
    ext p
    rw [Equiv.Perm.one_apply]
    have hcard : (Finset.univ.filter fun l : L ↦ p ∈ l).card = 3 := by
      simpa [Configuration.lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype] using
        Configuration.IsPointRegular.lineCount_eq (L := L) (r := 3) p
    obtain ⟨l₁, hl₁, l₂, hl₂, hlne⟩ := Finset.one_lt_card.mp (by omega :
      1 < (Finset.univ.filter fun l : L ↦ p ∈ l).card)
    rw [Finset.mem_filter] at hl₁ hl₂
    have h1' : (σ ^ n).pointEquiv p ∈ l₁ := by
      have hfix : (σ ^ n).lineEquiv l₁ = l₁ := by rw [hl, Equiv.Perm.one_apply]
      rw [← hfix, Configuration.Collineation.mem_iff]; exact hl₁.2
    have h2' : (σ ^ n).pointEquiv p ∈ l₂ := by
      have hfix : (σ ^ n).lineEquiv l₂ = l₂ := by rw [hl, Equiv.Perm.one_apply]
      rw [← hfix, Configuration.Collineation.mem_iff]; exact hl₂.2
    exact Configuration.PartialLinear.eq_of_ne_line hlne h1' hl₁.2 h2' hl₂.2
  exact Configuration.Collineation.ext hp hl

private lemma orbit_fiber_card_const {α β : Type*} [Finite α] [Finite β]
    [DecidableEq α] [DecidableEq β] (π₁ : Equiv.Perm α) (π₂ : Equiv.Perm β)
    (R : α → β → Prop) [∀ a b, Decidable (R a b)]
    (hR : ∀ a b, R (π₁ a) (π₂ b) ↔ R a b) (a : α) (b : β) :
    ∀ a' ∈ permOrbitFinset π₁ a,
      ((permOrbitFinset π₂ b).filter fun b' ↦ R a' b').card =
      ((permOrbitFinset π₂ b).filter fun b' ↦ R a b').card := by
  obtain ⟨_⟩ := nonempty_fintype β
  have hpow : ∀ (k : ℕ) (x : α) (y : β), R ((π₁ ^ k) x) ((π₂ ^ k) y) ↔ R x y := fun k x y ↦ by
    induction k generalizing x y with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hR, ih]
  intro a' ha'
  obtain ⟨k, rfl⟩ := (mem_permOrbitFinset π₁ a a').mp ha'
  refine (Finset.card_bij (fun b' _ ↦ (π₂ ^ k) b') ?_ ?_ ?_).symm
  · intro b' hb'
    rw [Finset.mem_filter] at hb' ⊢
    obtain ⟨r, rfl⟩ := (mem_permOrbitFinset π₂ b b').mp hb'.1
    exact ⟨(mem_permOrbitFinset π₂ b _).mpr ⟨k + r, by rw [pow_add, Equiv.Perm.mul_apply]⟩,
      (hpow k a _).mpr hb'.2⟩
  · intro b₁ _ b₂ _ h
    exact (π₂ ^ k).injective h
  · intro b' hb'
    rw [Finset.mem_filter] at hb'
    obtain ⟨r, hr_eq⟩ := (mem_permOrbitFinset π₂ b b').mp hb'.1
    have hle : k ≤ (k + 1) * orderOf π₂ := by have := orderOf_pos π₂; nlinarith
    have hsum : k + ((k + 1) * orderOf π₂ - k) = (k + 1) * orderOf π₂ := Nat.add_sub_cancel' hle
    let k' := (k + 1) * orderOf π₂ - k
    have hcancel : (π₂ ^ k) ((π₂ ^ k') b') = b' := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, hsum, pow_mul', pow_orderOf_eq_one, one_pow,
        Equiv.Perm.one_apply]
    refine ⟨(π₂ ^ k') b', Finset.mem_filter.mpr ⟨?_, ?_⟩, hcancel⟩
    · rw [← hr_eq]
      exact (mem_permOrbitFinset π₂ b _).mpr ⟨k' + r, by rw [pow_add, Equiv.Perm.mul_apply]⟩
    · have hmem : R ((π₁ ^ k) a) ((π₂ ^ k) ((π₂ ^ k') b')) := by rw [hcancel]; exact hb'.2
      exact (hpow k a ((π₂ ^ k') b')).mp hmem

private lemma orbit_double_counting {P L : Type*} [Membership P L] [Finite P] [Finite L]
    [Configuration.IsSymmetricConfig P L 3]
    (σ : Configuration.Collineation P L) {p : P} {l : L} (hpl : p ∈ l) :
    ∃ w u : ℕ, 1 ≤ w ∧ w ≤ 3 ∧ 1 ≤ u ∧ u ≤ 3 ∧
      permPeriod σ.pointEquiv p * w = permPeriod σ.lineEquiv l * u := by
  classical
  obtain ⟨_⟩ := nonempty_fintype P
  obtain ⟨_⟩ := nonempty_fintype L
  let OP := permOrbitFinset σ.pointEquiv p
  let OL := permOrbitFinset σ.lineEquiv l
  let F := (OP ×ˢ OL).filter fun x : P × L ↦ x.1 ∈ x.2
  let w := (OL.filter fun m : L ↦ p ∈ m).card
  let u := (OP.filter fun q : P ↦ q ∈ l).card
  have hrow : ∀ q ∈ OP, (OL.filter fun m : L ↦ q ∈ m).card = w :=
    orbit_fiber_card_const σ.pointEquiv σ.lineEquiv (· ∈ ·) (fun _ _ ↦ σ.mem_iff) p l
  have hcol : ∀ m ∈ OL, (OP.filter fun q : P ↦ q ∈ m).card = u :=
    orbit_fiber_card_const σ.lineEquiv σ.pointEquiv (fun m q ↦ q ∈ m) (fun _ _ ↦ σ.mem_iff) l p
  have hF1 : F.card = permPeriod σ.pointEquiv p * w := by
    rw [Finset.card_filter, Finset.sum_product]
    simp_rw [← Finset.card_filter]
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul, card_permOrbitFinset]
  have hF2 : F.card = permPeriod σ.lineEquiv l * u := by
    rw [Finset.card_filter, Finset.sum_product_right]
    simp_rw [← Finset.card_filter]
    rw [Finset.sum_congr rfl hcol, Finset.sum_const, smul_eq_mul, card_permOrbitFinset]
  have hw1 : 1 ≤ w := Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr
    ⟨self_mem_permOrbitFinset σ.lineEquiv l, hpl⟩⟩
  have hw3 : w ≤ 3 := by
    have hcard : (Finset.univ.filter fun m : L ↦ p ∈ m).card = 3 := by
      simpa [Configuration.lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype] using
        Configuration.IsPointRegular.lineCount_eq (L := L) (r := 3) p
    exact (Finset.card_le_card fun m hm ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ m, (Finset.mem_filter.mp hm).2⟩).trans_eq hcard
  have hu1 : 1 ≤ u := Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr
    ⟨self_mem_permOrbitFinset σ.pointEquiv p, hpl⟩⟩
  have hu3 : u ≤ 3 := by
    have hcard : (Finset.univ.filter fun q : P ↦ q ∈ l).card = 3 := by
      simpa [Configuration.pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype] using
        Configuration.IsLineRegular.pointCount_eq (P := P) (k := 3) l
    exact (Finset.card_le_card fun q hq ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ q, (Finset.mem_filter.mp hq).2⟩).trans_eq hcard
  exact ⟨w, u, hw1, hw3, hu1, hu3, hF1.symm.trans hF2⟩

private lemma factorization_eq_zero_of_le_three {w q : ℕ} (hw1 : 1 ≤ w) (hw3 : w ≤ 3)
    (hq2 : q ≠ 2) (hq3 : q ≠ 3) : w.factorization q = 0 := by
  by_cases hq1 : q = 1
  · subst hq1; simp
  · rcases (by omega : w = 1 ∨ w = 2 ∨ w = 3) with rfl | rfl | rfl
    · simp
    · exact Nat.factorization_eq_zero_of_not_dvd fun hd ↦ by
        rcases (Nat.dvd_prime (by decide)).mp hd with rfl | rfl <;> contradiction
    · exact Nat.factorization_eq_zero_of_not_dvd fun hd ↦ by
        rcases (Nat.dvd_prime (by decide)).mp hd with rfl | rfl <;> contradiction

private lemma factorization_permPeriod_eq_of_levi_walk {P L : Type*} [Membership P L]
    [Finite P] [Finite L] (hConn : IsConnectedSymmetricConfig P L)
    (σ : Configuration.Collineation P L) {q : ℕ} (hq2 : q ≠ 2) (hq3 : q ≠ 3) :
    ∀ {x y : P ⊕ L}, (Configuration.leviGraph P L).Walk x y →
      (Sum.elim (permPeriod σ.pointEquiv) (permPeriod σ.lineEquiv) x).factorization q =
      (Sum.elim (permPeriod σ.pointEquiv) (permPeriod σ.lineEquiv) y).factorization q := by
  have _ := hConn.isSymmetricConfig
  let f : P ⊕ L → ℕ := Sum.elim (permPeriod σ.pointEquiv) (permPeriod σ.lineEquiv)
  have hstep : ∀ {p : P} {l : L}, p ∈ l →
      (permPeriod σ.pointEquiv p).factorization q =
      (permPeriod σ.lineEquiv l).factorization q := by
    intro p l hpl
    obtain ⟨w, u, hw1, hw3, hu1, hu3, heq⟩ := orbit_double_counting σ hpl
    have hfac := congrArg (fun n : ℕ ↦ n.factorization q) heq
    rw [Nat.factorization_mul (permPeriod_ne_zero _ _) (by omega),
      Nat.factorization_mul (permPeriod_ne_zero _ _) (by omega)] at hfac
    have hwf := factorization_eq_zero_of_le_three hw1 hw3 hq2 hq3
    have huf := factorization_eq_zero_of_le_three hu1 hu3 hq2 hq3
    simpa [hwf, huf] using hfac
  have hadj : ∀ {x y : P ⊕ L}, (Configuration.leviGraph P L).Adj x y →
      (f x).factorization q = (f y).factorization q := by
    rintro (p | l) (p' | l') h
    · exact False.elim h
    · exact hstep h
    · exact (hstep h).symm
    · exact False.elim h
  intro x y w
  induction w with
  | nil => rfl
  | cons h _ ih => exact (hadj h).trans ih

private lemma dvd_card_of_orbit_closed {α : Type*} [Finite α] [DecidableEq α]
    (π : Equiv.Perm α) (m : ℕ) (T : Finset α)
    (hclosed : ∀ x ∈ T, permOrbitFinset π x ⊆ T)
    (hdvd : ∀ x ∈ T, m ∣ permPeriod π x) : m ∣ T.card := by
  suffices h : ∀ n : ℕ, ∀ S : Finset α, S.card ≤ n →
      (∀ x ∈ S, permOrbitFinset π x ⊆ S) → (∀ x ∈ S, m ∣ permPeriod π x) → m ∣ S.card from
    h T.card T le_rfl hclosed hdvd
  intro n
  induction n with
  | zero =>
    intro S hle _ _
    rw [Nat.le_zero.mp hle]; exact dvd_zero m
  | succ n ih =>
    intro S hle hcl hd
    by_cases hS : S = ∅
    · subst hS; simp
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have hsub : permOrbitFinset π x ⊆ S := hcl x hx
      have hpos : 0 < (permOrbitFinset π x).card := by
        rw [card_permOrbitFinset]; exact permPeriod_pos π x
      have hcard_eq : (S \ permOrbitFinset π x).card + (permOrbitFinset π x).card = S.card :=
        Finset.card_sdiff_add_card_eq_card hsub
      have hcl' :
          ∀ y ∈ S \ permOrbitFinset π x, permOrbitFinset π y ⊆ S \ permOrbitFinset π x := by
        intro y hy z hz
        rw [Finset.mem_sdiff] at hy ⊢
        refine ⟨hcl y hy.1 hz, fun hzx ↦ hy.2 ?_⟩
        rw [← permOrbitFinset_eq_of_mem π hzx, permOrbitFinset_eq_of_mem π hz]
        exact self_mem_permOrbitFinset π y
      have hd' : ∀ y ∈ S \ permOrbitFinset π x, m ∣ permPeriod π y :=
        fun y hy ↦ hd y (Finset.mem_sdiff.mp hy).1
      rw [← hcard_eq]
      exact dvd_add (ih _ (by omega) hcl' hd') (by rw [card_permOrbitFinset]; exact hd x hx)

private lemma fixed_closed_of_order_three {α : Type*}
    (τ : Equiv.Perm α) (hτ3 : τ ^ 3 = 1) (S : Finset α) (hS3 : S.card = 3)
    {x y : α} (hxS : x ∈ S) (hyS : y ∈ S) (hfix : τ x = x)
    (hclosed : ∀ z ∈ S, τ z ∈ S) : τ y = y := by
  classical
  have h3 : τ (τ (τ y)) = y := by
    have : (τ ^ 3) y = y := by rw [hτ3, Equiv.Perm.one_apply]
    simpa [pow_three] using this
  by_contra hne01
  have hy01 : y ≠ τ y := fun h ↦ hne01 h.symm
  have hne12 : τ y ≠ τ (τ y) := fun h ↦ hy01 (τ.injective h)
  have hne02 : y ≠ τ (τ y) := fun h ↦ hne01 (by rw [← h] at h3; exact h3)
  have hxy0 : x ≠ y := fun h ↦ hne01 (h ▸ hfix)
  have hxy1 : x ≠ τ y := fun h ↦ by subst h; exact hne12 hfix.symm
  have hxy2 : x ≠ τ (τ y) := fun h ↦ hxy0 (by rw [← hfix, h, h3])
  let S4 : Finset α := {x, y, τ y, τ (τ y)}
  have hS4_card : S4.card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [hxy0, hxy1, hxy2, hy01, hne02, hne12]
  have hS4_sub : S4 ⊆ S := by
    intro z hz
    simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact hxS
    · exact hyS
    · exact hclosed y hyS
    · exact hclosed (τ y) (hclosed y hyS)
  have hle4 := Finset.card_le_card hS4_sub
  omega

private lemma pow_eq_self_iff_factorization_three_le {α : Type*} [Finite α]
    (π : Equiv.Perm α) {v k₃ b : ℕ} (hv_ne : v ≠ 0) (hk₃_ne : k₃ ≠ 0)
    (hk₃_fac3 : k₃.factorization 3 = b - 1)
    (hk₃_fac_ne : ∀ {q : ℕ}, q ≠ 3 → k₃.factorization q = v.factorization q)
    (hordπ : orderOf π = v) (x : α) :
    (π ^ k₃) x = x ↔ (permPeriod π x).factorization 3 ≤ b - 1 := by
  have hdvd : permPeriod π x ∣ v := hordπ ▸ permPeriod_dvd_orderOf π x
  rw [pow_apply_eq_self_iff, ← Nat.factorization_le_iff_dvd (permPeriod_ne_zero _ _) hk₃_ne]
  refine ⟨fun hle ↦ by simpa [hk₃_fac3] using hle 3, fun hle3 q ↦ ?_⟩
  by_cases hq3 : q = 3
  · subst hq3; simpa [hk₃_fac3] using hle3
  · rw [hk₃_fac_ne hq3]
    exact ((Nat.factorization_le_iff_dvd (permPeriod_ne_zero _ _) hv_ne).mpr hdvd) q

/-- **Single-orbit transitivity on points** for any cyclic connected symmetric configuration `v_3`:
a collineation `σ` of order `Fintype.card P` acts transitively on `P`. -/
theorem cyclic_point_orbit_transitive {P L : Type*} [Membership P L] [Fintype P] [Finite L]
    (hConn : IsConnectedSymmetricConfig P L) {σ : Configuration.Collineation P L}
    (hord : orderOf σ = Fintype.card P) :
    ∀ p q : P, ∃ k : ℕ, (σ.pointEquiv ^ k) p = q := by
  classical
  obtain ⟨_⟩ := nonempty_fintype L
  have _ := hConn.partialLinear
  have _ := hConn.isSymmetricConfig
  have _ : Nonempty P := hConn.nonempty_points
  set v := Fintype.card P
  have hv7 : 7 ≤ v := (seven_le_card_points (P := P) (L := L)).1
  have hv_ne : v ≠ 0 := by omega
  have hordP : orderOf σ.pointEquiv = v := (orderOf_pointEquiv_eq σ).trans hord
  have hordL : orderOf σ.lineEquiv = v := (orderOf_lineEquiv_eq σ).trans hord
  let f : P → ℕ := permPeriod σ.pointEquiv
  let g : L → ℕ := permPeriod σ.lineEquiv
  have hlcm : (Finset.univ : Finset P).lcm f = v :=
    (lcm_permPeriod_eq_orderOf σ.pointEquiv).trans hordP
  have hf_dvd : ∀ p : P, f p ∣ v := fun p ↦ hordP ▸ permPeriod_dvd_orderOf σ.pointEquiv p
  have hg_dvd : ∀ l : L, g l ∣ v := fun l ↦ hordL ▸ permPeriod_dvd_orderOf σ.lineEquiv l
  by_cases hex : ∃ p : P, f p = v
  · obtain ⟨p₀, hp₀⟩ := hex
    have htr : ∀ q : P, ∃ k : ℕ, (σ.pointEquiv ^ k) p₀ = q := fun q ↦ by
      have huniv : permOrbitFinset σ.pointEquiv p₀ = Finset.univ :=
        Finset.eq_univ_of_card _
          (by rw [card_permOrbitFinset]; exact hp₀.trans Finset.card_univ.symm)
      exact (mem_permOrbitFinset σ.pointEquiv p₀ q).mp (huniv ▸ Finset.mem_univ q)
    intro p q
    obtain ⟨k₁, hk₁⟩ := htr p
    obtain ⟨k₂, hk₂⟩ := htr q
    have hle : k₁ ≤ (k₁ + 1) * v := by nlinarith
    have hsum : (k₁ + 1) * v - k₁ + k₁ = (k₁ + 1) * v := Nat.sub_add_cancel hle
    have hcancel : (σ.pointEquiv ^ ((k₁ + 1) * v - k₁)) p = p₀ := by
      rw [← hk₁, ← Equiv.Perm.mul_apply, ← pow_add, hsum, pow_mul', ← hordP,
        pow_orderOf_eq_one, one_pow, Equiv.Perm.one_apply]
    refine ⟨k₂ + ((k₁ + 1) * v - k₁), ?_⟩
    rw [pow_add, Equiv.Perm.mul_apply, hcancel, hk₂]
  · push Not at hex
    have hf_lt : ∀ p : P, f p < v := fun p ↦
      lt_of_le_of_ne (Nat.le_of_dvd (by omega) (hf_dvd p)) (hex p)
    have hfac_other : ∀ {q : ℕ}, q ≠ 2 → q ≠ 3 → ∀ p : P,
        (f p).factorization q = v.factorization q := fun {q} hq2 hq3 p ↦ by
      obtain ⟨p₁, hp₁⟩ := exists_mem_factorization_eq_lcm f (permPeriod_ne_zero _) q
      rw [hlcm] at hp₁
      obtain ⟨w⟩ := hConn.connected_leviGraph.preconnected (Sum.inl p) (Sum.inl p₁)
      exact (factorization_permPeriod_eq_of_levi_walk hConn σ hq2 hq3 w).trans hp₁
    set b := v.factorization 3
    have hb_pos : 1 ≤ b := by
      by_contra hb0
      have hb_eq : b = 0 := by omega
      obtain ⟨p₀, hp₀⟩ := exists_mem_factorization_eq_lcm f (permPeriod_ne_zero _) 2
      rw [hlcm] at hp₀
      have hfac_eq : (f p₀).factorization = v.factorization := by
        ext q
        by_cases hq2 : q = 2
        · subst hq2; exact hp₀
        · by_cases hq3 : q = 3
          · subst hq3
            have hle : (f p₀).factorization 3 ≤ b :=
              ((Nat.factorization_le_iff_dvd (permPeriod_ne_zero _ _) hv_ne).mpr (hf_dvd p₀)) 3
            omega
          · exact hfac_other hq2 hq3 p₀
      exact absurd (Nat.factorization_inj (permPeriod_ne_zero _ _) hv_ne hfac_eq) (hf_lt p₀).ne
    obtain ⟨k₃, hk₃⟩ := (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hv_ne).mpr hb_pos
    rw [pow_one] at hk₃
    have hk₃_ne : k₃ ≠ 0 := by omega
    have hk₃_fac3 : k₃.factorization 3 = b - 1 := by
      have h1 : v.factorization 3 = (3 : ℕ).factorization 3 + k₃.factorization 3 := by
        rw [hk₃, Nat.factorization_mul (by decide) hk₃_ne]; rfl
      have h33 : (3 : ℕ).factorization 3 = 1 := Nat.Prime.factorization_self (by decide)
      have h1' : b = 1 + k₃.factorization 3 := by simpa [b, h33] using h1
      omega
    have hk₃_fac_ne : ∀ {q : ℕ}, q ≠ 3 → k₃.factorization q = v.factorization q :=
      fun {q} hq3 ↦ by
        have h1 : v.factorization q = (3 : ℕ).factorization q + k₃.factorization q := by
          rw [hk₃, Nat.factorization_mul (by decide) hk₃_ne]; rfl
        have h3q : (3 : ℕ).factorization q = 0 := by
          by_cases hq1 : q = 1
          · subst hq1; simp
          · exact Nat.factorization_eq_zero_of_not_dvd fun hd ↦ by
              rcases (Nat.dvd_prime (by decide)).mp hd with rfl | rfl <;> contradiction
        omega
    let τ : Configuration.Collineation P L := σ ^ k₃
    have hτ3 : τ ^ 3 = 1 := by
      rw [← pow_mul, mul_comm, ← hk₃, ← hord, pow_orderOf_eq_one]
    let FP : Finset P := Finset.univ.filter fun p : P ↦ τ.pointEquiv p = p
    let FL : Finset L := Finset.univ.filter fun l : L ↦ τ.lineEquiv l = l
    have hp_FP_iff : ∀ p : P, p ∈ FP ↔ (f p).factorization 3 ≤ b - 1 := fun p ↦ by
      simp only [FP, Finset.mem_filter, Finset.mem_univ, true_and]
      change (σ ^ k₃).pointEquiv p = p ↔ _
      rw [collineation_pow_pointEquiv]
      exact pow_eq_self_iff_factorization_three_le σ.pointEquiv hv_ne hk₃_ne hk₃_fac3
        hk₃_fac_ne hordP p
    have hl_FL_iff : ∀ l : L, l ∈ FL ↔ (g l).factorization 3 ≤ b - 1 := fun l ↦ by
      simp only [FL, Finset.mem_filter, Finset.mem_univ, true_and]
      change (σ ^ k₃).lineEquiv l = l ↔ _
      rw [collineation_pow_lineEquiv]
      exact pow_eq_self_iff_factorization_three_le σ.lineEquiv hv_ne hk₃_ne hk₃_fac3
        hk₃_fac_ne hordL l
    have hnot_FP_fac3 : ∀ p : P, p ∉ FP → (f p).factorization 3 = b := fun p hp ↦ by
      have hle : (f p).factorization 3 ≤ b :=
        ((Nat.factorization_le_iff_dvd (permPeriod_ne_zero _ _) hv_ne).mpr (hf_dvd p)) 3
      have hgt : ¬ (f p).factorization 3 ≤ b - 1 := mt (hp_FP_iff p).mpr hp
      omega
    have hnot_FL_fac3 : ∀ l : L, l ∉ FL → (g l).factorization 3 = b := fun l hl ↦ by
      have hle : (g l).factorization 3 ≤ b :=
        ((Nat.factorization_le_iff_dvd (permPeriod_ne_zero _ _) hv_ne).mpr (hg_dvd l)) 3
      have hgt : ¬ (g l).factorization 3 ≤ b - 1 := mt (hl_FL_iff l).mpr hl
      omega
    have hex_not_FP : ∃ p : P, p ∉ FP := by
      obtain ⟨p₁, hp₁⟩ := exists_mem_factorization_eq_lcm f (permPeriod_ne_zero _) 3
      rw [hlcm] at hp₁
      refine ⟨p₁, fun hp ↦ ?_⟩
      have hle : b ≤ b - 1 := by simpa [hp₁, b] using (hp_FP_iff p₁).mp hp
      omega
    have hnot_FL_le_one : ∀ l : L, l ∉ FL → (FP.filter fun p : P ↦ p ∈ l).card ≤ 1 := by
      intro l hl
      rw [Finset.card_le_one]
      intro p₁ hp₁ p₂ hp₂
      rw [Finset.mem_filter] at hp₁ hp₂
      have h1' : p₁ ∈ τ.lineEquiv l := by
        rw [← (Finset.mem_filter.mp hp₁.1).2, Configuration.Collineation.mem_iff]; exact hp₁.2
      have h2' : p₂ ∈ τ.lineEquiv l := by
        rw [← (Finset.mem_filter.mp hp₂.1).2, Configuration.Collineation.mem_iff]; exact hp₂.2
      have hlne : l ≠ τ.lineEquiv l :=
        fun heq ↦ hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, heq.symm⟩)
      exact Configuration.PartialLinear.eq_of_ne_line hlne hp₁.2 hp₂.2 h1' h2'
    have hFP_FL_closed_line : ∀ {p : P} {l l' : L},
        p ∈ FP → l ∈ FL → p ∈ l → p ∈ l' → l' ∈ FL := by
      intro p l l' hp hl hpl hpl'
      have hfixp : τ.pointEquiv p = p := (Finset.mem_filter.mp hp).2
      have hfixl : τ.lineEquiv l = l := (Finset.mem_filter.mp hl).2
      have hτL : τ.lineEquiv ^ 3 = 1 := by rw [← collineation_pow_lineEquiv, hτ3]; rfl
      have hlc : (Finset.univ.filter fun m : L ↦ p ∈ m).card = 3 := by
        simpa [Configuration.lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype] using
          Configuration.IsPointRegular.lineCount_eq (L := L) (r := 3) p
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ l',
        fixed_closed_of_order_three τ.lineEquiv hτL (Finset.univ.filter fun m : L ↦ p ∈ m) hlc
          (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hpl⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ l', hpl'⟩) hfixl (fun m hm ↦ ?_)⟩
      rw [Finset.mem_filter] at hm ⊢
      exact ⟨Finset.mem_univ _, by rw [← hfixp, Configuration.Collineation.mem_iff]; exact hm.2⟩
    have hFP_FL_closed_pt : ∀ {p p' : P} {l : L},
        p ∈ FP → l ∈ FL → p ∈ l → p' ∈ l → p' ∈ FP := by
      intro p p' l hp hl hpl hp'l
      have hfixp : τ.pointEquiv p = p := (Finset.mem_filter.mp hp).2
      have hfixl : τ.lineEquiv l = l := (Finset.mem_filter.mp hl).2
      have hτP : τ.pointEquiv ^ 3 = 1 := by rw [← collineation_pow_pointEquiv, hτ3]; rfl
      have hpc : (Finset.univ.filter fun q : P ↦ q ∈ l).card = 3 := by
        simpa [Configuration.pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype] using
          Configuration.IsLineRegular.pointCount_eq (P := P) (k := 3) l
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ p',
        fixed_closed_of_order_three τ.pointEquiv hτP (Finset.univ.filter fun q : P ↦ q ∈ l) hpc
          (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpl⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ p', hp'l⟩) hfixp (fun q hq ↦ ?_)⟩
      rw [Finset.mem_filter] at hq ⊢
      exact ⟨Finset.mem_univ _, by rw [← hfixl, Configuration.Collineation.mem_iff]; exact hq.2⟩
    have hno_inc_FP_FL : ∀ p : P, ∀ l : L, p ∈ FP → p ∈ l → l ∉ FL := by
      intro p₀ l₀ hp₀ hpl₀ hl₀
      let Q : P ⊕ L → Prop := Sum.elim
        (fun p ↦ p ∈ FP ∧ ∃ l ∈ FL, p ∈ l)
        (fun l ↦ l ∈ FL ∧ ∃ p ∈ FP, p ∈ l)
      have hQ_adj : ∀ {x y : P ⊕ L}, (Configuration.leviGraph P L).Adj x y → (Q x ↔ Q y) := by
        rintro (p | l) (q | m) hadj
        · exact False.elim hadj
        · exact ⟨fun ⟨hp, l', hl', hpl'⟩ ↦ ⟨hFP_FL_closed_line hp hl' hpl' hadj, p, hp, hadj⟩,
            fun ⟨hm, p', hp', hp'm⟩ ↦ ⟨hFP_FL_closed_pt hp' hm hp'm hadj, m, hm, hadj⟩⟩
        · exact ⟨fun ⟨hl, p', hp', hp'l⟩ ↦ ⟨hFP_FL_closed_pt hp' hl hp'l hadj, l, hl, hadj⟩,
            fun ⟨hq, l', hl', hql'⟩ ↦ ⟨hFP_FL_closed_line hq hl' hql' hadj, q, hq, hadj⟩⟩
        · exact False.elim hadj
      have hQ_walk :
          ∀ {x y : P ⊕ L}, (Configuration.leviGraph P L).Walk x y → (Q x ↔ Q y) := by
        intro x y w
        induction w with
        | nil => rfl
        | cons h _ ih => exact (hQ_adj h).trans ih
      obtain ⟨p₁, hp₁⟩ := hex_not_FP
      obtain ⟨w⟩ := hConn.connected_leviGraph.preconnected (Sum.inl p₀) (Sum.inl p₁)
      exact hp₁ ((hQ_walk w).mp ⟨hp₀, l₀, hl₀, hpl₀⟩).1
    have hFP_card_le : 3 * FP.card ≤ v := by
      let F := (FP ×ˢ (Finset.univ \ FL)).filter fun x : P × L ↦ x.1 ∈ x.2
      have hF_lhs : F.card = 3 * FP.card := by
        rw [Finset.card_filter, Finset.sum_product]
        simp_rw [← Finset.card_filter]
        have hrow : ∀ p ∈ FP, ((Finset.univ \ FL).filter fun l : L ↦ p ∈ l).card = 3 := by
          intro p hp
          have heq : (Finset.univ \ FL).filter (fun l : L ↦ p ∈ l) =
              Finset.univ.filter (fun l : L ↦ p ∈ l) := by
            ext l
            simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨hno_inc_FP_FL p l hp h, h⟩⟩
          rw [heq]
          simpa [Configuration.lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype] using
            Configuration.IsPointRegular.lineCount_eq (L := L) (r := 3) p
        rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul, mul_comm]
      have hF_rhs : F.card ≤ (Finset.univ \ FL).card := by
        rw [Finset.card_filter, Finset.sum_product_right]
        simp_rw [← Finset.card_filter]
        calc (∑ l ∈ Finset.univ \ FL, (FP.filter fun p : P ↦ p ∈ l).card)
            ≤ ∑ _ ∈ Finset.univ \ FL, 1 := Finset.sum_le_sum fun l hl ↦
              hnot_FL_le_one l (Finset.mem_sdiff.mp hl).2
          _ = (Finset.univ \ FL).card := by simp
      have hcardL : (Finset.univ \ FL).card ≤ v := by
        calc (Finset.univ \ FL).card
            ≤ (Finset.univ : Finset L).card := Finset.card_le_card Finset.sdiff_subset
          _ = v := by rw [Finset.card_univ, (seven_le_card_points (P := P) (L := L)).2]
      omega
    have hFP_fac3 : ∀ p : P, p ∈ FP → (f p).factorization 3 = b - 1 := by
      intro p hp
      have hcard : (Finset.univ.filter fun l : L ↦ p ∈ l).card = 3 := by
        simpa [Configuration.lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype] using
          Configuration.IsPointRegular.lineCount_eq (L := L) (r := 3) p
      obtain ⟨l, hl⟩ := Finset.card_pos.mp (by omega :
        0 < (Finset.univ.filter fun l : L ↦ p ∈ l).card)
      have hpl : p ∈ l := (Finset.mem_filter.mp hl).2
      obtain ⟨w, u, hw1, hw3, _, _, heq⟩ := orbit_double_counting σ hpl
      have hfac := congrArg (fun n : ℕ ↦ n.factorization 3) heq
      rw [Nat.factorization_mul (permPeriod_ne_zero _ _) (by omega),
        Nat.factorization_mul (permPeriod_ne_zero _ _) (by omega)] at hfac
      have hwf : w.factorization 3 ≤ 1 := by
        rcases (by omega : w = 1 ∨ w = 2 ∨ w = 3) with rfl | rfl | rfl
        · simp
        · rw [Nat.factorization_eq_zero_of_not_dvd (by decide)]; decide
        · rw [Nat.Prime.factorization_self (by decide)]
      have hgl3 : (g l).factorization 3 = b := hnot_FL_fac3 l (hno_inc_FP_FL p l hp hpl)
      have hle1 : (f p).factorization 3 ≤ b - 1 := (hp_FP_iff p).mp hp
      have hfac' : (f p).factorization 3 + w.factorization 3 = b + u.factorization 3 := by
        simpa [f, g, hgl3] using hfac
      omega
    obtain ⟨p₀, hp₀_fac2⟩ := exists_mem_factorization_eq_lcm f (permPeriod_ne_zero _) 2
    rw [hlcm] at hp₀_fac2
    have hp₀_mem : p₀ ∈ FP := by
      by_contra hp₀_not
      have hfac_eq : (f p₀).factorization = v.factorization := by
        ext q
        by_cases hq2 : q = 2
        · subst hq2; exact hp₀_fac2
        · by_cases hq3 : q = 3
          · subst hq3; exact hnot_FP_fac3 p₀ hp₀_not
          · exact hfac_other hq2 hq3 p₀
      exact absurd (Nat.factorization_inj (permPeriod_ne_zero _ _) hv_ne hfac_eq) (hf_lt p₀).ne
    have hfp₀_eq : f p₀ = k₃ := by
      refine Nat.factorization_inj (permPeriod_ne_zero _ _) hk₃_ne ?_
      ext q
      by_cases hq2 : q = 2
      · subst hq2; exact hp₀_fac2.trans (hk₃_fac_ne (by decide)).symm
      · by_cases hq3 : q = 3
        · subst hq3; exact (hFP_fac3 p₀ hp₀_mem).trans hk₃_fac3.symm
        · exact (hfac_other hq2 hq3 p₀).trans (hk₃_fac_ne hq3).symm
    have hOP_sub : permOrbitFinset σ.pointEquiv p₀ ⊆ FP := fun q hq ↦ by
      rw [hp_FP_iff]; dsimp [f]; rw [permPeriod_eq_of_mem σ.pointEquiv hq]
      exact (hp_FP_iff p₀).mp hp₀_mem
    have hk₃_le_FP : k₃ ≤ FP.card := by
      calc k₃ = f p₀ := hfp₀_eq.symm
        _ = (permOrbitFinset σ.pointEquiv p₀).card := (card_permOrbitFinset _ _).symm
        _ ≤ FP.card := Finset.card_le_card hOP_sub
    have hFP_eq_k₃ : FP.card = k₃ := by omega
    let NP := Finset.univ \ FP
    have hNP_card : NP.card = 2 * k₃ := by
      have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ FP)
      rw [Finset.card_univ] at hadd
      have hadd' : NP.card + FP.card = v := hadd
      omega
    have hNP_closed : ∀ p ∈ NP, permOrbitFinset σ.pointEquiv p ⊆ NP := fun p hp q hq ↦ by
      rw [Finset.mem_sdiff] at hp ⊢
      refine ⟨Finset.mem_univ q, fun hqFP ↦ hp.2 ?_⟩
      rw [hp_FP_iff]; dsimp [f]; rw [← permPeriod_eq_of_mem σ.pointEquiv hq]
      exact (hp_FP_iff q).mp hqFP
    have h3b_dvd : 3 ^ b ∣ 2 * k₃ := by
      rw [← hNP_card]
      refine dvd_card_of_orbit_closed σ.pointEquiv (3 ^ b) NP hNP_closed fun p hp ↦ ?_
      rw [Nat.Prime.pow_dvd_iff_le_factorization (by decide) (permPeriod_ne_zero _ _),
        hnot_FP_fac3 p (Finset.mem_sdiff.mp hp).2]
    have hle_b :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by decide) (by omega : 2 * k₃ ≠ 0)).mp h3b_dvd
    have h2k₃_fac : (2 * k₃).factorization 3 = (2 : ℕ).factorization 3 + k₃.factorization 3 := by
      rw [Nat.factorization_mul (by decide) hk₃_ne]; rfl
    have h2_fac3 : (2 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    omega

private def collineationDual {P L : Type*} [Membership P L]
    (σ : Configuration.Collineation P L) :
    Configuration.Collineation (Configuration.Dual L) (Configuration.Dual P) where
  pointEquiv := Configuration.Dual.ofDual.trans (σ.lineEquiv.trans Configuration.Dual.toDual)
  lineEquiv := Configuration.Dual.ofDual.trans (σ.pointEquiv.trans Configuration.Dual.toDual)
  mem_iff' {l p} := by
    change Configuration.Dual.toDual (σ.lineEquiv (Configuration.Dual.ofDual l)) ∈
      Configuration.Dual.toDual (σ.pointEquiv (Configuration.Dual.ofDual p)) ↔ l ∈ p
    rw [Configuration.Dual.mem_toDual, σ.mem_iff, Configuration.Dual.ofDual_mem]

private lemma orderOf_collineationDual {P L : Type*} [Membership P L]
    (σ : Configuration.Collineation P L) :
    orderOf (collineationDual σ) = orderOf σ := by
  let φ : Configuration.Collineation P L ≃*
      Configuration.Collineation (Configuration.Dual L) (Configuration.Dual P) :=
    { toFun := collineationDual
      invFun := fun τ ↦
        { pointEquiv := Configuration.Dual.toDual.trans
            (τ.lineEquiv.trans Configuration.Dual.ofDual)
          lineEquiv := Configuration.Dual.toDual.trans
            (τ.pointEquiv.trans Configuration.Dual.ofDual)
          mem_iff' := fun {p l} ↦ by
            change Configuration.Dual.ofDual (τ.lineEquiv (Configuration.Dual.toDual p)) ∈
              Configuration.Dual.ofDual (τ.pointEquiv (Configuration.Dual.toDual l)) ↔ p ∈ l
            rw [Configuration.Dual.ofDual_mem, τ.mem_iff, Configuration.Dual.mem_toDual] }
      left_inv := fun _ ↦ by ext <;> rfl
      right_inv := fun _ ↦ by ext <;> rfl
      map_mul' := fun _ _ ↦ by ext <;> rfl }
  exact MulEquiv.orderOf_eq φ σ

/-- **Single-orbit transitivity on lines** for any cyclic connected symmetric configuration `v_3`:
a collineation `σ` of order `Fintype.card P` acts transitively on `L`. -/
theorem cyclic_line_orbit_transitive {P L : Type*} [Membership P L] [Fintype P] [Finite L]
    (hConn : IsConnectedSymmetricConfig P L) {σ : Configuration.Collineation P L}
    (hord : orderOf σ = Fintype.card P) :
    ∀ l m : L, ∃ k : ℕ, (σ.lineEquiv ^ k) l = m := by
  obtain ⟨_⟩ := nonempty_fintype L
  have _ := hConn.partialLinear
  have _ := hConn.isSymmetricConfig
  have _ : Nonempty P := hConn.nonempty_points
  have hConnDual : IsConnectedSymmetricConfig (Configuration.Dual L) (Configuration.Dual P) := by
    refine ⟨inferInstance, inferInstance, ?_⟩
    have e := Configuration.leviGraphDualIso P L
    have _ : Nonempty (Configuration.Dual L ⊕ Configuration.Dual P) :=
      ⟨e hConn.connected_leviGraph.nonempty.some⟩
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    obtain ⟨w⟩ := hConn.connected_leviGraph.preconnected (e.symm u) (e.symm v)
    simpa using (w.map e.toHom).reachable
  have hcard : Fintype.card (Configuration.Dual L) = Fintype.card P := by
    rw [Fintype.card_congr Configuration.Dual.ofDual]
    exact (seven_le_card_points (P := P) (L := L)).2
  have hordDual : orderOf (collineationDual σ) = Fintype.card (Configuration.Dual L) := by
    rw [orderOf_collineationDual, hord, hcard]
  intro l m
  obtain ⟨k, hk⟩ := cyclic_point_orbit_transitive hConnDual hordDual
    (Configuration.Dual.toDual l) (Configuration.Dual.toDual m)
  refine ⟨k, ?_⟩
  have hpow : ∀ n : ℕ, ((collineationDual σ).pointEquiv ^ n) (Configuration.Dual.toDual l) =
      Configuration.Dual.toDual ((σ.lineEquiv ^ n) l) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]; rfl
  rw [hpow] at hk
  exact Configuration.Dual.toDual.injective hk

end CyclicDefinitionsAndOrbits

section CyclicDifferenceRepresentation

private lemma perm_pow_zmod_val {α : Type*} (π : Equiv.Perm α) {v : ℕ}
    (hord : orderOf π = v) (n : ℕ) :
    π ^ (n : ZMod v).val = π ^ n := by
  rw [ZMod.val_natCast]
  have hdiv : v * (n / v) + n % v = n := Nat.div_add_mod n v
  have hpowv : π ^ v = 1 := hord ▸ pow_orderOf_eq_one π
  conv_rhs =>
    rw [← hdiv, add_comm, pow_add, pow_mul, hpowv, one_pow, mul_one]

/-- Every cyclic connected symmetric configuration `(P, L)` on `v = Fintype.card P` points is
isomorphic to `(ZMod v, Configuration.CyclicLine v {0, a, a + b})` for some `a, b : ZMod v` with
`({0, a, a + b} : Finset (ZMod v)).card = 3` and `Nat.gcd a.val (Nat.gcd b.val v) = 1`. -/
theorem exists_iso_cyclicLine {P L : Type*} [Membership P L] [Fintype P] [Finite L]
    (hConn : IsConnectedSymmetricConfig P L) {σ : Configuration.Collineation P L}
    (hord : orderOf σ = Fintype.card P) :
    ∃ a b : ZMod (Fintype.card P),
      ({0, a, a + b} : Finset (ZMod (Fintype.card P))).card = 3 ∧
      Nat.gcd a.val (Nat.gcd b.val (Fintype.card P)) = 1 ∧
      Nonempty (Configuration.Iso P L (ZMod (Fintype.card P))
        (Configuration.CyclicLine (Fintype.card P) {0, a, a + b})) := by
  classical
  obtain ⟨_⟩ := nonempty_fintype L
  have _ := hConn.partialLinear
  have _ := hConn.isSymmetricConfig
  have _ : Nonempty P := hConn.nonempty_points
  obtain ⟨p₀⟩ := hConn.nonempty_points
  set v := Fintype.card P
  have hv7 : 7 ≤ v := (seven_le_card_points (P := P) (L := L)).1
  have : NeZero v := ⟨by omega⟩
  have : Fact (1 < v) := ⟨by omega⟩
  have hordP : orderOf σ.pointEquiv = v := (orderOf_pointEquiv_eq σ).trans hord
  have hordL : orderOf σ.lineEquiv = v := (orderOf_lineEquiv_eq σ).trans hord
  have hlc : (Finset.univ.filter fun l : L ↦ p₀ ∈ l).card = 3 := by
    simpa [Configuration.lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype] using
      Configuration.IsPointRegular.lineCount_eq (L := L) (r := 3) p₀
  obtain ⟨l₀, hl₀⟩ := Finset.card_pos.mp (by omega :
    0 < (Finset.univ.filter fun l : L ↦ p₀ ∈ l).card)
  have hp₀l₀ : p₀ ∈ l₀ := (Finset.mem_filter.mp hl₀).2
  let toP : ZMod v → P := fun k ↦ (σ.pointEquiv ^ k.val) p₀
  let toL : ZMod v → L := fun s ↦ (σ.lineEquiv ^ s.val) l₀
  have htoP_nat : ∀ n : ℕ, toP (n : ZMod v) = (σ.pointEquiv ^ n) p₀ := fun n ↦ by
    dsimp only [toP]
    rw [perm_pow_zmod_val σ.pointEquiv hordP n]
  have htoL_nat : ∀ n : ℕ, toL (n : ZMod v) = (σ.lineEquiv ^ n) l₀ := fun n ↦ by
    dsimp only [toL]
    rw [perm_pow_zmod_val σ.lineEquiv hordL n]
  have hbijP : Function.Bijective toP :=
    (Fintype.bijective_iff_surjective_and_card toP).mpr ⟨fun p ↦ by
      obtain ⟨k, hk⟩ := cyclic_point_orbit_transitive hConn hord p₀ p
      exact ⟨(k : ZMod v), (htoP_nat k).trans hk⟩, by rw [ZMod.card]⟩
  have hbijL : Function.Bijective toL :=
    (Fintype.bijective_iff_surjective_and_card toL).mpr ⟨fun l ↦ by
      obtain ⟨s, hs⟩ := cyclic_line_orbit_transitive hConn hord l₀ l
      exact ⟨(s : ZMod v), (htoL_nat s).trans hs⟩,
      by rw [ZMod.card, (seven_le_card_points (P := P) (L := L)).2]⟩
  let eP : ZMod v ≃ P := Equiv.ofBijective toP hbijP
  let eL : ZMod v ≃ L := Equiv.ofBijective toL hbijL
  have hmem_iff : ∀ k s : ZMod v, eP k ∈ eL s ↔ eP (k - s) ∈ l₀ := fun k s ↦ by
    change toP k ∈ toL s ↔ toP (k - s) ∈ l₀
    have hk_eq : ((s.val + (k - s).val : ℕ) : ZMod v) = k := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
    have hp_eq : toP k = (σ ^ s.val).pointEquiv (toP (k - s)) := by
      calc toP k = toP ((s.val + (k - s).val : ℕ) : ZMod v) := by rw [hk_eq]
        _ = (σ.pointEquiv ^ (s.val + (k - s).val)) p₀ := htoP_nat _
        _ = (σ.pointEquiv ^ s.val) ((σ.pointEquiv ^ (k - s).val) p₀) := by
          rw [pow_add, Equiv.Perm.mul_apply]
        _ = (σ ^ s.val).pointEquiv (toP (k - s)) := by
          rw [collineation_pow_pointEquiv]
    have hl_eq : toL s = (σ ^ s.val).lineEquiv l₀ := by
      rw [collineation_pow_lineEquiv]
    rw [hp_eq, hl_eq, Configuration.Collineation.mem_iff]
  let D : Finset (ZMod v) := Finset.univ.filter fun d : ZMod v ↦ eP d ∈ l₀
  have h0D : (0 : ZMod v) ∈ D := by
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
    change (σ.pointEquiv ^ (0 : ZMod v).val) p₀ ∈ l₀
    simpa using hp₀l₀
  have hD_card : D.card = 3 := by
    have hbij : D.card = (Finset.univ.filter fun p : P ↦ p ∈ l₀).card :=
      Finset.card_bij (fun d _ ↦ eP d)
        (fun d hd ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2⟩)
        (fun _ _ _ _ h ↦ eP.injective h)
        (fun p hp ↦ ⟨eP.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [eP.apply_symm_apply]; exact (Finset.mem_filter.mp hp).2⟩, eP.apply_symm_apply p⟩)
    exact hbij.trans (by
      simpa [Configuration.pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype] using
        Configuration.IsLineRegular.pointCount_eq (P := P) (k := 3) l₀)
  obtain ⟨a, c, _, herase_eq⟩ := Finset.card_eq_two.mp (by
    rw [Finset.card_erase_of_mem h0D, hD_card] : (D.erase 0).card = 2)
  set b : ZMod v := c - a
  have hDeq' : D = {0, a, a + b} := by
    rw [← Finset.insert_erase h0D, herase_eq, add_sub_cancel]
  have hcard3 : ({0, a, a + b} : Finset (ZMod v)).card = 3 := hDeq' ▸ hD_card
  let iso : Configuration.Iso P L (ZMod v) (Configuration.CyclicLine v {0, a, a + b}) :=
    { pointEquiv := eP.symm
      lineEquiv := eL.symm.trans (Configuration.CyclicLine.equiv v {0, a, a + b}).symm
      mem_iff' := fun {p l} ↦ by
        obtain ⟨k, rfl⟩ := eP.surjective p
        obtain ⟨s, rfl⟩ := eL.surjective l
        simp only [Equiv.symm_apply_apply, Equiv.trans_apply,
          Configuration.CyclicLine.equiv_symm_apply, Configuration.CyclicLine.mem_iff]
        rw [← hDeq']
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hmem_iff k s).symm }
  have hConn' := (Iso.isConnectedSymmetricConfig_iff iso).mp hConn
  set g := Nat.gcd a.val (Nat.gcd b.val v)
  have hga : g ∣ a.val := Nat.gcd_dvd_left a.val _
  have hgb : g ∣ b.val := (Nat.gcd_dvd_right a.val _).trans (Nat.gcd_dvd_left b.val v)
  have hgv : g ∣ v := (Nat.gcd_dvd_right a.val _).trans (Nat.gcd_dvd_right b.val v)
  let Q : ZMod v ⊕ Configuration.CyclicLine v {0, a, a + b} → Prop :=
    Sum.elim (fun p ↦ g ∣ p.val) (fun l ↦ g ∣ l.shift.val)
  have hQ_adj : ∀ {x y : ZMod v ⊕ Configuration.CyclicLine v {0, a, a + b}},
      (Configuration.leviGraph (ZMod v) (Configuration.CyclicLine v {0, a, a + b})).Adj x y →
      (Q x ↔ Q y) := by
    have hdvd_mem : ∀ {p : ZMod v} {l : Configuration.CyclicLine v {0, a, a + b}},
        p ∈ l → (g ∣ p.val ↔ g ∣ l.shift.val) := fun {p l} hpl ↦ by
      rw [Configuration.CyclicLine.mem_iff] at hpl
      have hd_dvd : g ∣ (p - l.shift).val := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpl
        rcases hpl with h | h | h
        · rw [h]; simp
        · rw [h]; exact hga
        · rw [h, ZMod.val_add, Nat.dvd_mod_iff hgv]; exact dvd_add hga hgb
      conv_lhs =>
        rw [(add_sub_cancel l.shift p).symm, ZMod.val_add, Nat.dvd_mod_iff hgv]
      exact Nat.dvd_add_left hd_dvd
    rintro (p | l) (q | m) hadj
    · exact False.elim hadj
    · exact hdvd_mem hadj
    · exact (hdvd_mem hadj).symm
    · exact False.elim hadj
  have hQ_walk : ∀ {x y : ZMod v ⊕ Configuration.CyclicLine v {0, a, a + b}},
      (Configuration.leviGraph (ZMod v) (Configuration.CyclicLine v {0, a, a + b})).Walk x y →
      (Q x ↔ Q y) := fun w ↦ by
    induction w with
    | nil => rfl
    | cons h _ ih => exact (hQ_adj h).trans ih
  obtain ⟨w01⟩ := hConn'.connected_leviGraph.preconnected
    (Sum.inl (0 : ZMod v)) (Sum.inl (1 : ZMod v))
  have hQ1 : g ∣ (1 : ZMod v).val := (hQ_walk w01).mp (by simp [Q])
  rw [ZMod.val_one v] at hQ1
  exact ⟨a, b, hcard3, Nat.eq_one_of_dvd_one hQ1, ⟨iso⟩⟩

private lemma zmod_natCast_eq_iff_of_lt {v x y : ℕ} (hxv : x < v) (hyv : y < v) :
    (x : ZMod v) = (y : ZMod v) ↔ x = y := by
  have : NeZero v := ⟨by omega⟩
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt hxv, ZMod.val_natCast_of_lt hyv] at hv

private lemma natMod_cast_zmod {v : ℕ} (hv : 0 < v) (z : ℤ) :
    ((z.natMod v : ℕ) : ZMod v) = (z : ZMod v) := by
  have hnonneg : 0 ≤ z % (v : ℤ) := Int.emod_nonneg z (by omega)
  calc ((z.natMod v : ℕ) : ZMod v)
      = (((z % (v : ℤ)).toNat : ℤ) : ZMod v) := by rw [Int.natMod, Int.cast_natCast]
    _ = ((z % (v : ℤ) : ℤ) : ZMod v) := by rw [Int.toNat_of_nonneg hnonneg]
    _ = (z : ZMod v) := ZMod.intCast_mod z v

private lemma cyclicDiff_sub_inj_of_pl {v : ℕ} {D : Finset (ZMod v)}
    (hPL : Configuration.PartialLinear (ZMod v) (Configuration.CyclicLine v D))
    {x₁ y₁ x₂ y₂ : ZMod v} (hx₁ : x₁ ∈ D) (hy₁ : y₁ ∈ D) (hx₂ : x₂ ∈ D) (hy₂ : y₂ ∈ D)
    (hne : x₁ ≠ y₁) (hsub : x₁ - y₁ = x₂ - y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  let l₁ : Configuration.CyclicLine v D := ⟨0⟩
  let l₂ : Configuration.CyclicLine v D := ⟨x₁ - x₂⟩
  have h11 : x₁ ∈ l₁ := by rw [Configuration.CyclicLine.mem_iff, sub_zero]; exact hx₁
  have h21 : y₁ ∈ l₁ := by rw [Configuration.CyclicLine.mem_iff, sub_zero]; exact hy₁
  have h12 : x₁ ∈ l₂ := by
    rw [Configuration.CyclicLine.mem_iff, show x₁ - (x₁ - x₂) = x₂ by ring]; exact hx₂
  have h22 : y₁ ∈ l₂ := by
    rw [Configuration.CyclicLine.mem_iff, show y₁ - (x₁ - x₂) = y₂ by linear_combination -hsub]
    exact hy₂
  have hleq : l₁ = l₂ := Configuration.PartialLinear.eq_of_ne_point hne h11 h21 h12 h22
  have hsh : (0 : ZMod v) = x₁ - x₂ := congrArg Configuration.CyclicLine.shift hleq
  have hx : x₁ = x₂ := by linear_combination -hsh
  subst hx
  exact ⟨rfl, by linear_combination -hsub⟩

/-- Exact partial-linearity and `3`-symmetry criterion for a cyclically ordered triple
`(a, b, c)` with `1 ≤ a, b, c` and `a + b + c = v`: `(ZMod v, CyclicLine v {0, a, a + b})` is a
partial linear `3`-symmetric configuration if and only if `a, b, c ≤ v - 3`, `a, b, c` are
pairwise distinct, and `2 * a ≠ v`, `2 * b ≠ v`, `2 * c ≠ v`. -/
theorem cyclicDiffConfig_partialLinear_iff {v a b c : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hsum : a + b + c = v) :
    (Configuration.PartialLinear (ZMod v)
        (Configuration.CyclicLine v {0, (a : ZMod v), (a + b : ZMod v)}) ∧
      Configuration.IsSymmetricConfig (ZMod v)
        (Configuration.CyclicLine v {0, (a : ZMod v), (a + b : ZMod v)}) 3) ↔
      a ≤ v - 3 ∧ b ≤ v - 3 ∧ c ≤ v - 3 ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ 2 * a ≠ v ∧ 2 * b ≠ v ∧ 2 * c ≠ v := by
  have hv3 : 3 ≤ v := by omega
  have : NeZero v := ⟨by omega⟩
  let D : Finset (ZMod v) := {0, (a : ZMod v), (a + b : ZMod v)}
  have h0a : (0 : ZMod v) ≠ (a : ZMod v) := by
    intro h
    have h' : ((0 : ℕ) : ZMod v) = (a : ZMod v) := by simpa using h
    have := (zmod_natCast_eq_iff_of_lt (v := v) (x := 0) (y := a) (by omega) (by omega)).mp h'
    omega
  have h0ab : (0 : ZMod v) ≠ (a + b : ZMod v) := by
    intro h
    have h' : ((0 : ℕ) : ZMod v) = ((a + b : ℕ) : ZMod v) := by push_cast; simpa using h
    have := (zmod_natCast_eq_iff_of_lt (v := v) (x := 0) (y := a + b) (by omega) (by omega)).mp h'
    omega
  have haab : (a : ZMod v) ≠ (a + b : ZMod v) := by
    intro h
    have h' : (a : ZMod v) = ((a + b : ℕ) : ZMod v) := by push_cast; exact h
    have := (zmod_natCast_eq_iff_of_lt (v := v) (x := a) (y := a + b) (by omega) (by omega)).mp h'
    omega
  have hD_card : D.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair haab]; simp [h0a, h0ab]
  have hSym : Configuration.IsSymmetricConfig (ZMod v) (Configuration.CyclicLine v D) 3 :=
    { pointCount_eq := fun l ↦ (Configuration.CyclicLine.pointCount_eq D l).trans hD_card
      lineCount_eq := fun p ↦ (Configuration.CyclicLine.lineCount_eq D p).trans hD_card }
  have hv_cast : (a : ZMod v) + (b : ZMod v) + (c : ZMod v) = 0 := by
    have h0 : ((a + b + c : ℕ) : ZMod v) = 0 := by rw [hsum, ZMod.natCast_self]
    push_cast at h0; exact h0
  have h0D : (0 : ZMod v) ∈ D := Finset.mem_insert_self _ _
  have haD : (a : ZMod v) ∈ D := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have habD : (a + b : ZMod v) ∈ D :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  constructor
  · rintro ⟨hPL, _⟩
    have hab : a ≠ b := fun h ↦ by
      subst h
      exact haab (cyclicDiff_sub_inj_of_pl hPL haD h0D habD haD h0a.symm (by ring)).1
    have hac : a ≠ c := fun h ↦ by
      subst h
      exact h0a.symm (cyclicDiff_sub_inj_of_pl hPL haD h0D h0D habD h0a.symm
        (by linear_combination hv_cast)).1
    have hbc : b ≠ c := fun h ↦ by
      subst h
      exact h0ab.symm (cyclicDiff_sub_inj_of_pl hPL habD haD h0D habD haab.symm
        (by linear_combination hv_cast)).1
    have ha2 : 2 * a ≠ v := fun h ↦ by
      have h2a : (2 : ZMod v) * (a : ZMod v) = 0 := by
        have hz : ((2 * a : ℕ) : ZMod v) = 0 := by rw [h, ZMod.natCast_self]
        push_cast at hz; exact hz
      exact h0a.symm (cyclicDiff_sub_inj_of_pl hPL haD h0D h0D haD h0a.symm
        (by linear_combination h2a)).1
    have hb2 : 2 * b ≠ v := fun h ↦ by
      have h2b : (2 : ZMod v) * (b : ZMod v) = 0 := by
        have hz : ((2 * b : ℕ) : ZMod v) = 0 := by rw [h, ZMod.natCast_self]
        push_cast at hz; exact hz
      exact haab.symm (cyclicDiff_sub_inj_of_pl hPL habD haD haD habD haab.symm
        (by linear_combination h2b)).1
    have hc2 : 2 * c ≠ v := fun h ↦ by
      have h2c : (2 : ZMod v) * (c : ZMod v) = 0 := by
        have hz : ((2 * c : ℕ) : ZMod v) = 0 := by rw [h, ZMod.natCast_self]
        push_cast at hz; exact hz
      exact h0ab (cyclicDiff_sub_inj_of_pl hPL h0D habD habD h0D h0ab
        (by linear_combination -2 * hv_cast + h2c)).1
    exact ⟨by omega, by omega, by omega, hab, hac, hbc, ha2, hb2, hc2⟩
  · rintro ⟨_, _, _, hab, hac, hbc, ha2, hb2, hc2⟩
    refine ⟨Configuration.CyclicLine.partialLinear_of_sub_inj fun x hx y hy z hz w hw hsub ↦ ?_,
      hSym⟩
    by_cases hxy : x = y
    · exact Or.inl hxy
    · refine Or.inr ?_
      have hzw : z ≠ w := fun h ↦ hxy (by linear_combination hsub + h)
      have hrep : ∀ u₁ ∈ D, ∀ u₂ ∈ D, u₁ ≠ u₂ →
          (u₁ = (a : ZMod v) ∧ u₂ = 0 ∧ u₁ - u₂ = (a : ZMod v)) ∨
          (u₁ = 0 ∧ u₂ = (a : ZMod v) ∧ u₁ - u₂ = ((b + c : ℕ) : ZMod v)) ∨
          (u₁ = (a + b : ZMod v) ∧ u₂ = (a : ZMod v) ∧ u₁ - u₂ = (b : ZMod v)) ∨
          (u₁ = (a : ZMod v) ∧ u₂ = (a + b : ZMod v) ∧ u₁ - u₂ = ((a + c : ℕ) : ZMod v)) ∨
          (u₁ = (a + b : ZMod v) ∧ u₂ = 0 ∧ u₁ - u₂ = ((a + b : ℕ) : ZMod v)) ∨
          (u₁ = 0 ∧ u₂ = (a + b : ZMod v) ∧ u₁ - u₂ = (c : ZMod v)) := by
        intro u₁ hu₁ u₂ hu₂ hne
        simp only [D, Finset.mem_insert, Finset.mem_singleton] at hu₁ hu₂
        rcases hu₁ with rfl | rfl | rfl <;> rcases hu₂ with rfl | rfl | rfl
        · exact absurd rfl hne
        · right; left; exact ⟨rfl, rfl, by push_cast; linear_combination -hv_cast⟩
        · right; right; right; right; right; exact ⟨rfl, rfl, by linear_combination -hv_cast⟩
        · left; exact ⟨rfl, rfl, by ring⟩
        · exact absurd rfl hne
        · right; right; right; left; exact ⟨rfl, rfl, by push_cast; linear_combination -hv_cast⟩
        · right; right; right; right; left; exact ⟨rfl, rfl, by push_cast; ring⟩
        · right; right; left; exact ⟨rfl, rfl, by ring⟩
        · exact absurd rfl hne
      have eq_nat := fun {n₁ n₂ : ℕ} (h1 : n₁ < v) (h2 : n₂ < v) (heq : (n₁ : ZMod v) = n₂) ↦
        (zmod_natCast_eq_iff_of_lt h1 h2).mp heq
      rcases hrep x hx y hy hxy with ⟨rfl, _, hxyd⟩ | ⟨rfl, _, hxyd⟩ | ⟨rfl, _, hxyd⟩ |
          ⟨rfl, _, hxyd⟩ | ⟨rfl, _, hxyd⟩ | ⟨rfl, _, hxyd⟩ <;>
        rcases hrep z hz w hw hzw with ⟨rfl, _, hzwd⟩ | ⟨rfl, _, hzwd⟩ | ⟨rfl, _, hzwd⟩ |
          ⟨rfl, _, hzwd⟩ | ⟨rfl, _, hzwd⟩ | ⟨rfl, _, hzwd⟩
      all_goals
        first
        | rfl
        | (have hnat := eq_nat (by omega) (by omega) (hxyd.symm.trans (hsub.trans hzwd)); omega)

/-- Exact connectivity criterion for a cyclically ordered triple `(a, b, c)` with `1 ≤ a, b, c`
and `a + b + c = v`: the Levi incidence graph of `(ZMod v, CyclicLine v {0, a, a + b})` is
connected if and only if `Nat.gcd a (Nat.gcd b c) = 1`. -/
theorem cyclicDiffConfig_connected_iff {v a b c : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hsum : a + b + c = v) :
    (Configuration.leviGraph (ZMod v)
        (Configuration.CyclicLine v {0, (a : ZMod v), (a + b : ZMod v)})).Connected ↔
      Nat.gcd a (Nat.gcd b c) = 1 := by
  have hv3 : 3 ≤ v := by omega
  have : NeZero v := ⟨by omega⟩
  have : Fact (1 < v) := ⟨by omega⟩
  let D : Finset (ZMod v) := {0, (a : ZMod v), (a + b : ZMod v)}
  let G := Configuration.leviGraph (ZMod v) (Configuration.CyclicLine v D)
  constructor
  · intro hConn
    set g := Nat.gcd a (Nat.gcd b c)
    have hga : g ∣ a := Nat.gcd_dvd_left a _
    have hgb : g ∣ b := (Nat.gcd_dvd_right a _).trans (Nat.gcd_dvd_left b c)
    have hgc : g ∣ c := (Nat.gcd_dvd_right a _).trans (Nat.gcd_dvd_right b c)
    have hgv : g ∣ v := hsum ▸ dvd_add (dvd_add hga hgb) hgc
    have hval_a : (a : ZMod v).val = a := ZMod.val_natCast_of_lt (by omega)
    have hval_ab : ((a : ZMod v) + (b : ZMod v)).val = a + b := by
      have hcast_ab : (a : ZMod v) + (b : ZMod v) = ((a + b : ℕ) : ZMod v) :=
        (Nat.cast_add a b).symm
      rw [hcast_ab, ZMod.val_natCast_of_lt (by omega)]
    let Q : ZMod v ⊕ Configuration.CyclicLine v D → Prop :=
      Sum.elim (fun p ↦ g ∣ p.val) (fun l ↦ g ∣ l.shift.val)
    have hQ_adj : ∀ {x y : ZMod v ⊕ Configuration.CyclicLine v D}, G.Adj x y → (Q x ↔ Q y) := by
      have hdvd_mem : ∀ {p : ZMod v} {l : Configuration.CyclicLine v D},
          p ∈ l → (g ∣ p.val ↔ g ∣ l.shift.val) := fun {p l} hpl ↦ by
        rw [Configuration.CyclicLine.mem_iff] at hpl
        have hd_dvd : g ∣ (p - l.shift).val := by
          simp only [D, Finset.mem_insert, Finset.mem_singleton] at hpl
          rcases hpl with h | h | h
          · rw [h]; simp
          · rw [h, hval_a]; exact hga
          · rw [h, hval_ab]; exact dvd_add hga hgb
        conv_lhs =>
          rw [(add_sub_cancel l.shift p).symm, ZMod.val_add, Nat.dvd_mod_iff hgv]
        exact Nat.dvd_add_left hd_dvd
      rintro (p | l) (q | m) hadj
      · exact False.elim hadj
      · exact hdvd_mem hadj
      · exact (hdvd_mem hadj).symm
      · exact False.elim hadj
    have hQ_walk : ∀ {x y : ZMod v ⊕ Configuration.CyclicLine v D},
        G.Walk x y → (Q x ↔ Q y) := fun w ↦ by
      induction w with
      | nil => rfl
      | cons h _ ih => exact (hQ_adj h).trans ih
    obtain ⟨w01⟩ := hConn.preconnected (Sum.inl (0 : ZMod v)) (Sum.inl (1 : ZMod v))
    have hQ1 : g ∣ (1 : ZMod v).val := (hQ_walk w01).mp (by simp [Q])
    rw [ZMod.val_one v] at hQ1
    exact Nat.eq_one_of_dvd_one hQ1
  · intro hgcd
    have hstep_d : ∀ (p d : ZMod v), d ∈ D → G.Reachable (Sum.inl p) (Sum.inl (p + d)) := by
      intro p d hd
      let l : Configuration.CyclicLine v D := ⟨p⟩
      have hp0 : p ∈ l := by
        rw [Configuration.CyclicLine.mem_iff, sub_self]; exact Finset.mem_insert_self 0 _
      have hpd : p + d ∈ l := by
        rw [Configuration.CyclicLine.mem_iff, add_sub_cancel_left]; exact hd
      exact (Configuration.leviGraph_adj_inl_inr.mpr hp0).reachable.trans
        (Configuration.leviGraph_adj_inr_inl.mpr hpd).reachable
    have hstep_a : ∀ p : ZMod v, G.Reachable (Sum.inl p) (Sum.inl (p + a)) := fun p ↦
      hstep_d p a (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hstep_ab : ∀ p : ZMod v, G.Reachable (Sum.inl p) (Sum.inl (p + (a + b))) := fun p ↦
      hstep_d p (a + b)
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have hstep_b : ∀ p : ZMod v, G.Reachable (Sum.inl p) (Sum.inl (p + b)) := fun p ↦ by
      have h1 := hstep_a (p + b)
      have h2 := hstep_ab p
      rw [show p + b + (a : ZMod v) = p + (a + b) by ring] at h1
      exact h2.trans h1.symm
    have hstep_c : ∀ p : ZMod v, G.Reachable (Sum.inl p) (Sum.inl (p + c)) := fun p ↦ by
      have h := (hstep_ab (p + c)).symm
      have hv0 : ((a + b + c : ℕ) : ZMod v) = 0 := by rw [hsum, ZMod.natCast_self]
      push_cast at hv0
      rw [show p + (c : ZMod v) + (a + b) = p by linear_combination hv0] at h
      exact h
    have hcomb : ∀ x y z : ℕ, G.Reachable (Sum.inl (0 : ZMod v))
        (Sum.inl ((x * a + y * b + z * c : ℕ) : ZMod v)) := by
      intro x y z
      induction z with
      | zero =>
        induction y with
        | zero =>
          induction x with
          | zero => simp
          | succ x ihx =>
            rw [show (((x + 1) * a + 0 * b + 0 * c : ℕ) : ZMod v) =
              ((x * a + 0 * b + 0 * c : ℕ) : ZMod v) + a by push_cast; ring]
            exact ihx.trans (hstep_a _)
        | succ y ihy =>
          rw [show ((x * a + (y + 1) * b + 0 * c : ℕ) : ZMod v) =
            ((x * a + y * b + 0 * c : ℕ) : ZMod v) + b by push_cast; ring]
          exact ihy.trans (hstep_b _)
      | succ z ihz =>
        rw [show ((x * a + y * b + (z + 1) * c : ℕ) : ZMod v) =
          ((x * a + y * b + z * c : ℕ) : ZMod v) + c by push_cast; ring]
        exact ihz.trans (hstep_c _)
    have hreach1 : G.Reachable (Sum.inl (0 : ZMod v)) (Sum.inl (1 : ZMod v)) := by
      set gbc := Nat.gcd b c
      have h1 : (Nat.gcd a gbc : ℤ) = a * Nat.gcdA a gbc + gbc * Nat.gcdB a gbc :=
        Int.gcd_eq_gcd_ab a gbc
      have h2 : (gbc : ℤ) = b * Nat.gcdA b c + c * Nat.gcdB b c := Int.gcd_eq_gcd_ab b c
      rw [hgcd] at h1
      have h1_int :
          (1 : ℤ) = a * Nat.gcdA a gbc + (b * Nat.gcdA b c + c * Nat.gcdB b c) * Nat.gcdB a gbc :=
        by linear_combination h1 + Nat.gcdB a gbc * h2
      have hbez : (1 : ZMod v) = (Nat.gcdA a gbc : ZMod v) * a +
          ((Nat.gcdB a gbc * Nat.gcdA b c : ℤ) : ZMod v) * b +
          ((Nat.gcdB a gbc * Nat.gcdB b c : ℤ) : ZMod v) * c := by
        have h1' := congrArg (Int.cast : ℤ → ZMod v) h1_int
        push_cast at h1' ⊢
        linear_combination h1'
      let x := (Nat.gcdA a gbc).natMod v
      let y := (Nat.gcdB a gbc * Nat.gcdA b c).natMod v
      let z := (Nat.gcdB a gbc * Nat.gcdB b c).natMod v
      have heq1 : ((x * a + y * b + z * c : ℕ) : ZMod v) = 1 := by
        push_cast
        rw [natMod_cast_zmod (by omega), natMod_cast_zmod (by omega), natMod_cast_zmod (by omega)]
        exact hbez.symm
      simpa [heq1] using hcomb x y z
    let shiftHom : ZMod v → G →g G := fun q ↦
      { toFun := Sum.map (· + q) (fun l ↦ ⟨l.shift + q⟩)
        map_rel' := by
          rintro (p | l) (p' | l') hadj
          · exact False.elim hadj
          · change (p + q) - (l'.shift + q) ∈ D
            rw [show (p + q) - (l'.shift + q) = p - l'.shift by ring]; exact hadj
          · change (p' + q) - (l.shift + q) ∈ D
            rw [show (p' + q) - (l.shift + q) = p' - l.shift by ring]; exact hadj
          · exact False.elim hadj }
    have hreach_nat :
        ∀ n : ℕ, G.Reachable (Sum.inl (0 : ZMod v)) (Sum.inl (n : ZMod v)) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        obtain ⟨w⟩ := hreach1
        have hw' := (w.map (shiftHom (n : ZMod v))).reachable
        rw [show ((n + 1 : ℕ) : ZMod v) = 1 + (n : ZMod v) by push_cast; ring]
        exact ih.trans (by simpa [shiftHom] using hw')
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨Sum.inl 0, fun u ↦ ?_⟩
    rcases u with p | l
    · simpa using hreach_nat p.val
    · have hl : l.shift ∈ l := by
        rw [Configuration.CyclicLine.mem_iff, sub_self]; exact Finset.mem_insert_self 0 _
      have hrl : G.Reachable (Sum.inl (0 : ZMod v)) (Sum.inl l.shift) := by
        simpa using hreach_nat l.shift.val
      exact hrl.trans (Configuration.leviGraph_adj_inl_inr.mpr hl).reachable

/-- Exact validity and connectedness equivalence for cyclic difference triples `(a, b, c)` with
`1 ≤ a, b, c` and `a + b + c = v`: `(ZMod v, Configuration.CyclicLine v {0, a, a + b})` is a
connected symmetric configuration `v_3` if and only if `a, b, c ≤ v - 3`, `a, b, c` are pairwise
distinct, `2 * a ≠ v`, `2 * b ≠ v`, `2 * c ≠ v`, and `Nat.gcd a (Nat.gcd b c) = 1`. -/
theorem cyclicDiffConfig_valid {v a b c : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hsum : a + b + c = v) :
    IsConnectedSymmetricConfig (ZMod v)
        (Configuration.CyclicLine v {0, (a : ZMod v), (a + b : ZMod v)}) ↔
      a ≤ v - 3 ∧ b ≤ v - 3 ∧ c ≤ v - 3 ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      2 * a ≠ v ∧ 2 * b ≠ v ∧ 2 * c ≠ v ∧
      Nat.gcd a (Nat.gcd b c) = 1 := by
  rw [isConnectedSymmetricConfig_iff, ← and_assoc,
    cyclicDiffConfig_partialLinear_iff ha hb hc hsum,
    cyclicDiffConfig_connected_iff ha hb hc hsum]
  tauto

end CyclicDifferenceRepresentation

end Papers.arxiv_2108_06795

end
