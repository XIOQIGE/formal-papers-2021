module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behnam Khosravi, Cheryl E. Praeger, "Normal
   edge-transitive Cayley graphs and Frattini-like subgroups", arXiv:2102.10876 (v1),
   https://arxiv.org/abs/2102.10876, DOI: https://doi.org/10.1016/j.jalgebra.2021.03.035.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_10876.Defs
public import PaperLib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Set.Card

/-!
# Dihedral Automorphisms, Transitive Generating Examples, and Classification

Dihedral group automorphism structure, transitive generating set examples, Cayley graph
isomorphisms, and structural classification of transitive inverse-closed generating sets for
`DihedralGroup n` ($n \ge 3$) from Behnam Khosravi and Cheryl E. Praeger, *Normal edge-transitive
Cayley graphs and Frattini-like subgroups* (`arXiv:2102.10876v1`), formalized under standard Lean
axioms.

Under `a := DihedralGroup.r (1 : ZMod n)` and `b := DihedralGroup.sr (0 : ZMod n)`, we have
`a ^ i = DihedralGroup.r i` and `b * a ^ i = DihedralGroup.sr i`; since Lean's `MulAut` multiplies
by left composition (`(σ * τ) x = σ (τ x)`), the right-exponential product $\tau_u \varphi^j$
corresponds to `dihedralAffAut n u j = dihedralPhi n ^ j * dihedralTauUnit n u`.

## Main declarations
* Automorphisms: `dihedralAffAut`, `dihedralPhi`, `dihedralTauUnit`, `dihedralTau`,
  `dihedralPhiSubgroup`, `dihedralTauSubgroup`, `existsUnique_dihedralAffAut`,
  `isComplement'_dihedralPhiSubgroup_dihedralTauSubgroup`.
* Examples & graphs: `dihedralGenSetC2`, `dihedralPairSet`, `dihedralAllReflections`,
  `autSetStab_dihedralGenSetC2`, `cayleyGraphDihedralPairSetIsoCycle`,
  `cayleyGraphDihedralAllReflectionsIsoCompleteBipartite`.
* Classification: `dihedralTransDivisor`, `dihedralRotPowSubgroup`, `dihedralReflCoset`,
  `dihedral_transitiveGenSet_coset_decomp`, `dihedralCosetQuotientAction`,
  `dihedral_transitiveGenSet_of_singleton_zero`, `dihedral_transitiveGenSet_of_pair_zero`,
  `dihedral_transitiveGenSet_of_pair_zero_eq_n`.

## Source correspondence
* `main.tex` (`arXiv:2102.10876v1`): Section 2 affine automorphisms
  (lines 280–291), Example 3.4(a)–(d) (``, lines 541–556), and Theorem 4.1(a)–(d)
  (``, lines 564–594).

## Formalization Notes
None. -/

public section

namespace Papers.arxiv_2102_10876

/-! ### 1. Dihedral Automorphisms and Affine Decomposition -/

section DihedralAutomorphisms

/-- The dihedral automorphism sending `r x ↦ r (u * x)` and `sr x ↦ sr (u * x + j)`,
corresponding to $\tau_u \varphi^j$ in right-exponential notation ($\varphi^j \circ \tau_u$
in function composition). -/
def dihedralAffAut (n : ℕ) (u : (ZMod n)ˣ) (j : ZMod n) : MulAut (DihedralGroup n) :=
  DihedralGroup.autOfAffine n ⟨Multiplicative.ofAdd j, u⟩
theorem dihedralAffAut_def (n : ℕ) (u : (ZMod n)ˣ) (j : ZMod n) :
    dihedralAffAut n u j = DihedralGroup.autOfAffine n ⟨Multiplicative.ofAdd j, u⟩ := (rfl)

@[simp, grind =] theorem dihedralAffAut_r (n : ℕ) (u : (ZMod n)ˣ) (j x : ZMod n) :
    dihedralAffAut n u j (DihedralGroup.r x) = DihedralGroup.r ((u : ZMod n) * x) :=
  DihedralGroup.autOfAffine_r n ⟨Multiplicative.ofAdd j, u⟩ x

@[simp, grind =] theorem dihedralAffAut_sr (n : ℕ) (u : (ZMod n)ˣ) (j x : ZMod n) :
    dihedralAffAut n u j (DihedralGroup.sr x) = DihedralGroup.sr ((u : ZMod n) * x + j) :=
  DihedralGroup.autOfAffine_sr n ⟨Multiplicative.ofAdd j, u⟩ x

@[simp, grind =] theorem dihedralAffAut_one (n : ℕ) : dihedralAffAut n 1 0 = 1 := by
  ext x; rcases x with i | i <;> simp

@[simp, grind =] theorem dihedralAffAut_mul (n : ℕ) (u₁ u₂ : (ZMod n)ˣ) (j₁ j₂ : ZMod n) :
    dihedralAffAut n u₁ j₁ * dihedralAffAut n u₂ j₂ =
      dihedralAffAut n (u₁ * u₂) (j₁ + (u₁ : ZMod n) * j₂) := by
  ext x; rcases x with i | i <;> simp [MulAut.mul_apply] <;> ring

@[simp, grind =] theorem dihedralAffAut_inv (n : ℕ) (u : (ZMod n)ˣ) (j : ZMod n) :
    (dihedralAffAut n u j)⁻¹ = dihedralAffAut n u⁻¹ (-((u⁻¹ : (ZMod n)ˣ) : ZMod n) * j) := by
  apply mul_eq_one_iff_inv_eq.mp
  rw [dihedralAffAut_mul, mul_inv_cancel, neg_mul, mul_neg, ← mul_assoc, Units.mul_inv,
    one_mul, add_neg_cancel, dihedralAffAut_one]

/-- The affine parameterization `(u, j) ↦ dihedralAffAut n u j` is injective for every $n$. -/
theorem dihedralAffAut_injective (n : ℕ) :
    Function.Injective (fun p : (ZMod n)ˣ × ZMod n ↦ dihedralAffAut n p.1 p.2) := by
  rintro ⟨u₁, j₁⟩ ⟨u₂, j₂⟩ h; have hsr := congrArg (fun σ ↦ σ (DihedralGroup.sr 0)) h
  have hr := congrArg (fun σ ↦ σ (DihedralGroup.r 1)) h
  simp only [dihedralAffAut_sr, mul_zero, zero_add, DihedralGroup.sr.injEq] at hsr
  simp only [dihedralAffAut_r, mul_one, DihedralGroup.r.injEq] at hr
  exact Prod.ext (Units.ext hr) hsr

@[simp, grind =] theorem dihedralAffAut_eq_iff {n : ℕ} {u₁ u₂ : (ZMod n)ˣ} {j₁ j₂ : ZMod n} :
    dihedralAffAut n u₁ j₁ = dihedralAffAut n u₂ j₂ ↔ u₁ = u₂ ∧ j₁ = j₂ :=
  ⟨fun h ↦ Prod.ext_iff.mp (@dihedralAffAut_injective n (u₁, j₁) (u₂, j₂) h),
    fun ⟨hu, hj⟩ ↦ hu ▸ hj ▸ rfl⟩

/-- For $n \ge 3$, the affine parameterization `(u, j) ↦ dihedralAffAut n u j` is bijective. -/
theorem dihedralAffAut_bijective {n : ℕ} (hn : 3 ≤ n) :
    Function.Bijective (fun p : (ZMod n)ˣ × ZMod n ↦ dihedralAffAut n p.1 p.2) :=
  ⟨dihedralAffAut_injective n, fun σ ↦
    let ⟨g, hg⟩ := (DihedralGroup.affineToMulAut_bijective (by omega) (by omega)).2 σ
    ⟨(g.right, g.left.toAdd), by simpa [dihedralAffAut_def] using hg⟩⟩

/-- Unique affine decomposition of every automorphism of `DihedralGroup n` for $n \ge 3$. -/
theorem existsUnique_dihedralAffAut {n : ℕ} (hn : 3 ≤ n) (σ : MulAut (DihedralGroup n)) :
    ∃! p : (ZMod n)ˣ × ZMod n, dihedralAffAut n p.1 p.2 = σ :=
  (dihedralAffAut_bijective hn).existsUnique σ

/-- Every automorphism of `DihedralGroup n` ($n \ge 3$) has the form `dihedralAffAut n u j`. -/
theorem exists_dihedralAffAut {n : ℕ} (hn : 3 ≤ n) (σ : MulAut (DihedralGroup n)) :
    ∃ (u : (ZMod n)ˣ) (j : ZMod n), dihedralAffAut n u j = σ :=
  let ⟨⟨u, j⟩, h⟩ := (dihedralAffAut_bijective hn).2 σ; ⟨u, j, h⟩

/-- The translation automorphism $\varphi \in \mathrm{Aut}(D_{2n})$ fixing rotations and shifting
reflections by $1$: `r i ↦ r i`, `sr i ↦ sr (i + 1)`. -/
def dihedralPhi (n : ℕ) : MulAut (DihedralGroup n) := dihedralAffAut n 1 1
theorem dihedralPhi_def (n : ℕ) : dihedralPhi n = dihedralAffAut n 1 1 := (rfl)

@[simp, grind =] theorem dihedralPhi_r (n : ℕ) (i : ZMod n) :
    dihedralPhi n (DihedralGroup.r i) = DihedralGroup.r i := by simp [dihedralPhi]

@[simp, grind =] theorem dihedralPhi_sr (n : ℕ) (i : ZMod n) :
    dihedralPhi n (DihedralGroup.sr i) = DihedralGroup.sr (i + 1) := by simp [dihedralPhi]

/-- Natural powers of `dihedralPhi n` equal affine translations by `(k : ZMod n)`. -/
theorem dihedralPhi_pow (n k : ℕ) : dihedralPhi n ^ k = dihedralAffAut n 1 (k : ZMod n) := by
  induction k with | zero => simp | succ k ih =>
    rw [pow_succ, ih, dihedralPhi_def, dihedralAffAut_mul, one_mul, Units.val_one, one_mul,
      Nat.cast_succ, add_comm]

/-- Integer powers of `dihedralPhi n` equal affine translations by `(k : ZMod n)`. -/
theorem dihedralPhi_zpow (n : ℕ) (k : ℤ) : dihedralPhi n ^ k = dihedralAffAut n 1 (k : ZMod n) := by
  cases k with
  | ofNat m => simpa using dihedralPhi_pow n m
  | negSucc m => rw [zpow_negSucc, dihedralPhi_pow, dihedralAffAut_inv]; simp [Int.cast_negSucc]

@[simp, grind =] theorem dihedralPhi_pow_r (n k : ℕ) (i : ZMod n) :
    (dihedralPhi n ^ k) (DihedralGroup.r i) = DihedralGroup.r i := by rw [dihedralPhi_pow]; simp

@[simp, grind =] theorem dihedralPhi_pow_sr (n k : ℕ) (i : ZMod n) :
    (dihedralPhi n ^ k) (DihedralGroup.sr i) = DihedralGroup.sr (i + (k : ZMod n)) := by
  rw [dihedralPhi_pow]; simp

@[simp, grind =] theorem dihedralPhi_zpow_r (n : ℕ) (k : ℤ) (i : ZMod n) :
    (dihedralPhi n ^ k) (DihedralGroup.r i) = DihedralGroup.r i := by rw [dihedralPhi_zpow]; simp

@[simp, grind =] theorem dihedralPhi_zpow_sr (n : ℕ) (k : ℤ) (i : ZMod n) :
    (dihedralPhi n ^ k) (DihedralGroup.sr i) = DihedralGroup.sr (i + (k : ZMod n)) := by
  rw [dihedralPhi_zpow]; simp

/-- The translation automorphism `dihedralPhi n` has exact order $n$. -/
theorem orderOf_dihedralPhi (n : ℕ) : orderOf (dihedralPhi n) = n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · refine orderOf_eq_zero_iff'.mpr fun k hk hpow ↦ ?_
    rw [dihedralPhi_pow, ← dihedralAffAut_one 0, dihedralAffAut_eq_iff] at hpow
    have h0 : (k : ℤ) = 0 := hpow.2; omega
  · refine orderOf_eq_of_pow_and_pow_div_prime ?_ fun p hp hpn ↦ ?_
    · rw [dihedralPhi_pow, ZMod.natCast_self, dihedralAffAut_one]
    · intro hpow; rw [dihedralPhi_pow, ← dihedralAffAut_one n, dihedralAffAut_eq_iff] at hpow
      have hdvd : n ∣ n / p := (ZMod.natCast_eq_zero_iff (n / p) n).mp hpow.2
      have hle := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpn)
        hp.pos) hdvd
      have hlt := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hp.one_lt; omega

/-- The scaling automorphism $\tau_u \in \mathrm{Aut}(D_{2n})$ associated to a unit
$u \in (\mathbb{Z}/n\mathbb{Z})^\times$: `r i ↦ r (u * i)` and `sr i ↦ sr (u * i)`. -/
def dihedralTauUnit (n : ℕ) (u : (ZMod n)ˣ) : MulAut (DihedralGroup n) := dihedralAffAut n u 0
theorem dihedralTauUnit_def (n : ℕ) (u : (ZMod n)ˣ) :
    dihedralTauUnit n u = dihedralAffAut n u 0 := (rfl)

@[simp, grind =] theorem dihedralTauUnit_r (n : ℕ) (u : (ZMod n)ˣ) (i : ZMod n) :
    dihedralTauUnit n u (DihedralGroup.r i) = DihedralGroup.r ((u : ZMod n) * i) := by
  simp [dihedralTauUnit]

@[simp, grind =] theorem dihedralTauUnit_sr (n : ℕ) (u : (ZMod n)ˣ) (i : ZMod n) :
    dihedralTauUnit n u (DihedralGroup.sr i) = DihedralGroup.sr ((u : ZMod n) * i) := by
  simp [dihedralTauUnit]

@[simp, grind =] theorem dihedralTauUnit_one (n : ℕ) : dihedralTauUnit n 1 = 1 :=
  dihedralAffAut_one n

@[simp, grind =] theorem dihedralTauUnit_mul (n : ℕ) (u₁ u₂ : (ZMod n)ˣ) :
    dihedralTauUnit n u₁ * dihedralTauUnit n u₂ = dihedralTauUnit n (u₁ * u₂) := by
   simp [dihedralTauUnit]

@[simp, grind =] theorem dihedralTauUnit_inv (n : ℕ) (u : (ZMod n)ˣ) :
    (dihedralTauUnit n u)⁻¹ = dihedralTauUnit n u⁻¹ := by simp [dihedralTauUnit]

/-- Decomposition `dihedralPhi n ^ j * dihedralTauUnit n u = dihedralAffAut n u j`. -/
theorem dihedralPhi_pow_mul_dihedralTauUnit (n : ℕ) (u : (ZMod n)ˣ) (j : ℕ) :
    dihedralPhi n ^ j * dihedralTauUnit n u = dihedralAffAut n u (j : ZMod n) := by
  rw [dihedralPhi_pow, dihedralTauUnit_def, dihedralAffAut_mul, one_mul, Units.val_one, one_mul,
    add_zero]

/-- Integer-power decomposition `dihedralPhi n ^ j * dihedralTauUnit n u = dihedralAffAut n u j`. -/
theorem dihedralPhi_zpow_mul_dihedralTauUnit (n : ℕ) (u : (ZMod n)ˣ) (j : ℤ) :
    dihedralPhi n ^ j * dihedralTauUnit n u = dihedralAffAut n u (j : ZMod n) := by
  rw [dihedralPhi_zpow, dihedralTauUnit_def, dihedralAffAut_mul, one_mul, Units.val_one, one_mul,
    add_zero]

/-- The scaling automorphism $\tau_k \in \mathrm{Aut}(D_{2n})$ for $k \in \mathbb{N}$ coprime to
$n$: `r i ↦ r (k * i)` and `sr i ↦ sr (k * i)`. -/
def dihedralTau (n k : ℕ) (hk : Nat.Coprime k n) : MulAut (DihedralGroup n) :=
  dihedralTauUnit n (ZMod.unitOfCoprime k hk)
theorem dihedralTau_def (n k : ℕ) (hk : Nat.Coprime k n) :
    dihedralTau n k hk = dihedralTauUnit n (ZMod.unitOfCoprime k hk) := (rfl)

@[simp, grind =] theorem dihedralTau_r (n k : ℕ) (hk : Nat.Coprime k n) (i : ZMod n) :
    dihedralTau n k hk (DihedralGroup.r i) = DihedralGroup.r ((k : ZMod n) * i) := by
   simp [dihedralTau]

@[simp, grind =] theorem dihedralTau_sr (n k : ℕ) (hk : Nat.Coprime k n) (i : ZMod n) :
    dihedralTau n k hk (DihedralGroup.sr i) = DihedralGroup.sr ((k : ZMod n) * i) := by
   simp [dihedralTau]

/-- The cyclic translation subgroup $A = \langle \varphi \rangle \le \mathrm{Aut}(D_{2n})$. -/
def dihedralPhiSubgroup (n : ℕ) : Subgroup (MulAut (DihedralGroup n)) :=
  Subgroup.zpowers (dihedralPhi n)
theorem dihedralPhiSubgroup_def (n : ℕ) :
    dihedralPhiSubgroup n = Subgroup.zpowers (dihedralPhi n) := (rfl)

@[simp, grind =] theorem mem_dihedralPhiSubgroup_iff {n : ℕ} {σ : MulAut (DihedralGroup n)} :
    σ ∈ dihedralPhiSubgroup n ↔ ∃ j : ZMod n, dihedralAffAut n 1 j = σ := by
  rw [dihedralPhiSubgroup_def, Subgroup.mem_zpowers_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨(k : ZMod n), (dihedralPhi_zpow n k).symm.trans hk⟩, fun ⟨j, hj⟩ ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · exact ⟨j, (dihedralPhi_zpow 0 j).trans hj⟩
  · have : NeZero n := ⟨hn0⟩
    exact ⟨(j.val : ℤ), by rw [dihedralPhi_zpow, Int.cast_natCast, ZMod.natCast_zmod_val, hj]⟩

theorem dihedralPhiSubgroup_eq_map_affineTranslationSubgroup (n : ℕ) : dihedralPhiSubgroup n =
      (TauCeti.affineTranslationSubgroup (ZMod n)).map (DihedralGroup.affineToMulAut n) := by
  ext σ; rw [mem_dihedralPhiSubgroup_iff, Subgroup.mem_map]
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨⟨Multiplicative.ofAdd j, 1⟩,
      (TauCeti.mem_affineTranslationSubgroup_iff _).mpr rfl,
      by simpa [dihedralAffAut_def] using hj⟩, fun ⟨g, hg, hEq⟩ ↦ ⟨g.left.toAdd, ?_⟩⟩
  rw [TauCeti.mem_affineTranslationSubgroup_iff] at hg
  rw [← hEq, DihedralGroup.affineToMulAut_apply, dihedralAffAut_def]
  congr 1; exact SemidirectProduct.ext rfl hg.symm

/-- Conjugation formula for `dihedralAffAut` on translations. -/
theorem dihedralAffAut_conj_translation (n : ℕ) (u : (ZMod n)ˣ) (b j : ZMod n) :
    dihedralAffAut n u b * dihedralAffAut n 1 j * (dihedralAffAut n u b)⁻¹ =
      dihedralAffAut n 1 ((u : ZMod n) * j) := by
  apply mul_inv_eq_iff_eq_mul.mpr
  rw [dihedralAffAut_mul, dihedralAffAut_mul, mul_one, one_mul, Units.val_one, one_mul]
  congr 1; ring

/-- For $n \ge 3$, `dihedralPhiSubgroup n` is normal in `MulAut (DihedralGroup n)`. -/
theorem normal_dihedralPhiSubgroup {n : ℕ} (hn : 3 ≤ n) : (dihedralPhiSubgroup n).Normal := by
  refine ⟨fun x hx σ ↦ ?_⟩; obtain ⟨j, rfl⟩ := mem_dihedralPhiSubgroup_iff.mp hx
  obtain ⟨u, b, rfl⟩ := exists_dihedralAffAut hn σ; exact mem_dihedralPhiSubgroup_iff.mpr
    ⟨(u : ZMod n) * j, (dihedralAffAut_conj_translation n u b j).symm⟩

/-- Multiplicative isomorphism
$\langle \varphi \rangle \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/n\mathbb{Z})$. -/
noncomputable def dihedralPhiSubgroupMulEquiv (n : ℕ) :
    dihedralPhiSubgroup n ≃* Multiplicative (ZMod n) :=
  let f : Multiplicative (ZMod n) →* dihedralPhiSubgroup n :=
    { toFun := fun x ↦ ⟨dihedralAffAut n 1 x.toAdd, mem_dihedralPhiSubgroup_iff.mpr ⟨x.toAdd, rfl⟩⟩
      map_one' := Subtype.ext (dihedralAffAut_one n)
      map_mul' := fun x y ↦ Subtype.ext (by
        change dihedralAffAut n 1 (x.toAdd + y.toAdd) =
          dihedralAffAut n 1 x.toAdd * dihedralAffAut n 1 y.toAdd
        rw [dihedralAffAut_mul, mul_one, Units.val_one, one_mul]) }
  (MulEquiv.ofBijective f
    ⟨fun x y h ↦ Multiplicative.toAdd.injective
        ((dihedralAffAut_eq_iff.mp (congrArg Subtype.val h)).2),
      fun ⟨_, hσ⟩ ↦ let ⟨j, hj⟩ := mem_dihedralPhiSubgroup_iff.mp hσ
        ⟨Multiplicative.ofAdd j, Subtype.ext hj⟩⟩).symm

theorem natCard_dihedralPhiSubgroup (n : ℕ) : Nat.card (dihedralPhiSubgroup n) = n := by
  rw [Nat.card_congr (dihedralPhiSubgroupMulEquiv n).toEquiv, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod]

/-- The scaling subgroup $T = \{\tau_u \mid u \in (\mathbb{Z}/n\mathbb{Z})^\times\} \le
\mathrm{Aut}(D_{2n})$. -/
def dihedralTauSubgroup (n : ℕ) : Subgroup (MulAut (DihedralGroup n)) :=
  (TauCeti.affineLinearSubgroup (ZMod n)).map (DihedralGroup.affineToMulAut n)
theorem dihedralTauSubgroup_def (n : ℕ) : dihedralTauSubgroup n =
      (TauCeti.affineLinearSubgroup (ZMod n)).map (DihedralGroup.affineToMulAut n) := (rfl)

@[simp, grind =] theorem mem_dihedralTauSubgroup_iff {n : ℕ} {σ : MulAut (DihedralGroup n)} :
    σ ∈ dihedralTauSubgroup n ↔ ∃ u : (ZMod n)ˣ, dihedralTauUnit n u = σ := by
  rw [dihedralTauSubgroup_def, Subgroup.mem_map]
  refine ⟨fun ⟨g, hg, hEq⟩ ↦ ⟨g.right, ?_⟩,
    fun ⟨u, hu⟩ ↦ ⟨⟨1, u⟩, (TauCeti.mem_affineLinearSubgroup_iff _).mpr rfl,
      by simpa [dihedralTauUnit_def, dihedralAffAut_def] using hu⟩⟩
  rw [TauCeti.mem_affineLinearSubgroup_iff] at hg
  rw [← hEq, DihedralGroup.affineToMulAut_apply, dihedralTauUnit_def, dihedralAffAut_def]
  congr 1; exact SemidirectProduct.ext (Multiplicative.toAdd.injective hg.symm) rfl

/-- Multiplicative isomorphism $T \simeq^* (\mathbb{Z}/n\mathbb{Z})^\times$. -/
noncomputable def dihedralTauSubgroupMulEquiv (n : ℕ) : dihedralTauSubgroup n ≃* (ZMod n)ˣ :=
  let f : (ZMod n)ˣ →* dihedralTauSubgroup n :=
    { toFun := fun u ↦ ⟨dihedralTauUnit n u, mem_dihedralTauSubgroup_iff.mpr ⟨u, rfl⟩⟩
      map_one' := Subtype.ext (dihedralTauUnit_one n)
      map_mul' := fun u₁ u₂ ↦ Subtype.ext (dihedralTauUnit_mul n u₁ u₂).symm }
  (MulEquiv.ofBijective f
    ⟨fun _ _ h ↦ (dihedralAffAut_eq_iff.mp (congrArg Subtype.val h)).1,
      fun ⟨_, hσ⟩ ↦ let ⟨u, hu⟩ := mem_dihedralTauSubgroup_iff.mp hσ
        ⟨u, Subtype.ext hu⟩⟩).symm

theorem natCard_dihedralTauSubgroup (n : ℕ) [NeZero n] :
    Nat.card (dihedralTauSubgroup n) = Nat.totient n := by
  rw [Nat.card_congr (dihedralTauSubgroupMulEquiv n).toEquiv, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient]

/-- For $n \ge 3$, `dihedralTauSubgroup n` is the point stabilizer of `DihedralGroup.sr 0` in
`MulAut (DihedralGroup n)`. -/
theorem mem_dihedralTauSubgroup_iff_fix_sr_zero {n : ℕ} (hn : 3 ≤ n)
    {σ : MulAut (DihedralGroup n)} :
    σ ∈ dihedralTauSubgroup n ↔ σ (DihedralGroup.sr 0) = DihedralGroup.sr 0 := by
  rw [mem_dihedralTauSubgroup_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ by rw [← hu, dihedralTauUnit_sr, mul_zero], fun hfix ↦ ?_⟩
  obtain ⟨u, j, rfl⟩ := exists_dihedralAffAut hn σ
  simp only [dihedralAffAut_sr, mul_zero, zero_add, DihedralGroup.sr.injEq] at hfix
  exact ⟨u, by rw [hfix, dihedralTauUnit_def]⟩

/-- For $n \ge 3$, $\mathrm{Aut}(D_{2n})$ decomposes as the internal semidirect product
`dihedralPhiSubgroup n ⋊ dihedralTauSubgroup n`. -/
theorem isComplement'_dihedralPhiSubgroup_dihedralTauSubgroup {n : ℕ} (hn : 3 ≤ n) :
    (dihedralPhiSubgroup n).IsComplement' (dihedralTauSubgroup n) := by
  have : NeZero n := ⟨by omega⟩
  rw [Subgroup.isComplement'_iff_card_mul_and_disjoint, natCard_dihedralPhiSubgroup,
    natCard_dihedralTauSubgroup, DihedralGroup.natCard_mulAut hn]
  refine ⟨rfl, Subgroup.disjoint_def.mpr fun hφ hτ ↦ ?_⟩
  obtain ⟨j, rfl⟩ := mem_dihedralPhiSubgroup_iff.mp hφ
  obtain ⟨u, hu⟩ := mem_dihedralTauSubgroup_iff.mp hτ
  rw [← (dihedralAffAut_eq_iff.mp hu).2, dihedralAffAut_one]

/-- Transport of the setwise stabilizer $\mathrm{Aut}(G; C)$ under an automorphism $\sigma$. -/
theorem autSetStab_image_mulAut {G : Type*} [Group G] (σ : MulAut G) (C : Set G) :
    autSetStab G (σ '' C) = (autSetStab G C).map (MulAut.conj σ).toMonoidHom := by
  ext τ; rw [mem_autSetStab_iff, Subgroup.mem_map]; refine ⟨fun hτ ↦ ⟨σ⁻¹ * τ * σ, ?_, ?_⟩, ?_⟩
  · rw [mem_autSetStab_iff]; ext x; rw [Set.mem_image]; refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, rfl⟩
      have hmem : τ (σ y) ∈ τ '' (σ '' C) := Set.mem_image_of_mem τ (Set.mem_image_of_mem σ hy)
      rw [hτ] at hmem; simp only [Set.mem_image] at hmem; obtain ⟨w, hw, hweq⟩ := hmem
      convert hw using 1; simp [MulAut.mul_apply, MulAut.inv_apply, ← hweq]
    · intro hx
      have hmem : σ x ∈ σ '' C := Set.mem_image_of_mem σ hx
      rw [← hτ] at hmem; simp only [Set.mem_image] at hmem; obtain ⟨_, ⟨y, hy, rfl⟩, hyeq⟩ := hmem
      exact ⟨y, hy, by simp [MulAut.mul_apply, MulAut.inv_apply, hyeq]⟩
  · ext x; simp [MulAut.conj_apply, MulAut.mul_apply]
  · rintro ⟨α, hα, rfl⟩; ext y; rw [Set.mem_image, Set.mem_image]; refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨α x, apply_mem_of_mem_autSetStab hα hx, by simp [MulAut.conj_apply]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨σ (α⁻¹ x), ⟨α⁻¹ x, apply_mem_of_mem_autSetStab ((autSetStab G C).inv_mem hα) hx, rfl⟩,
        by simp [MulAut.conj_apply]⟩

end DihedralAutomorphisms

/-! ### 2. Transitive Generating Sets and Cayley Graphs on Dihedral Groups -/

section DihedralTransitiveExamples

private lemma unit_val_ne_zero_of_three_le {n : ℕ} (hn : 3 ≤ n) (u : (ZMod n)ˣ) :
    (u : ZMod n) ≠ 0 := by
  intro h0
  have h1 : (1 : ZMod n) = 0 := by
    calc (1 : ZMod n) = (u : ZMod n) * ((u⁻¹ : (ZMod n)ˣ) : ZMod n) := (Units.mul_inv u).symm
      _ = 0 := by rw [h0, zero_mul]
  exact absurd (ZMod.one_eq_zero_iff.mp h1) (by omega)

/-- The two-reflection generating set $C_2 = \{b, ba\} = \{\mathrm{sr}(0), \mathrm{sr}(1)\}$ of
`DihedralGroup n`. -/
def dihedralGenSetC2 (n : ℕ) : Set (DihedralGroup n) := {DihedralGroup.sr 0, DihedralGroup.sr 1}
theorem dihedralGenSetC2_def (n : ℕ) :
    dihedralGenSetC2 n = {DihedralGroup.sr 0, DihedralGroup.sr 1} := (rfl)

@[simp, grind =] theorem mem_dihedralGenSetC2_iff {n : ℕ} {x : DihedralGroup n} :
    x ∈ dihedralGenSetC2 n ↔ x = DihedralGroup.sr 0 ∨ x = DihedralGroup.sr 1 := Iff.rfl

/-- The two-reflection subset $D_i = \{ba^i, ba^{i+1}\} = \{\mathrm{sr}(i), \mathrm{sr}(i+1)\}$
of `DihedralGroup n`. -/
def dihedralPairSet (n : ℕ) (i : ZMod n) : Set (DihedralGroup n) :=
  {DihedralGroup.sr i, DihedralGroup.sr (i + 1)}
theorem dihedralPairSet_def (n : ℕ) (i : ZMod n) :
    dihedralPairSet n i = {DihedralGroup.sr i, DihedralGroup.sr (i + 1)} := (rfl)

@[simp, grind =] theorem mem_dihedralPairSet_iff {n : ℕ} {i : ZMod n} {x : DihedralGroup n} :
    x ∈ dihedralPairSet n i ↔ x = DihedralGroup.sr i ∨ x = DihedralGroup.sr (i + 1) := Iff.rfl

@[simp] theorem dihedralPairSet_zero (n : ℕ) : dihedralPairSet n 0 = dihedralGenSetC2 n := by
  ext x; simp [dihedralPairSet, dihedralGenSetC2]

/-- The set $C' = \{ba^i \mid i \in \mathbb{Z}/n\mathbb{Z}\}$ of all reflections in
`DihedralGroup n`. -/
def dihedralAllReflections (n : ℕ) : Set (DihedralGroup n) := Set.range DihedralGroup.sr
theorem dihedralAllReflections_def (n : ℕ) :
    dihedralAllReflections n = Set.range DihedralGroup.sr := (rfl)

@[simp, grind =] theorem mem_dihedralAllReflections_iff {n : ℕ} {x : DihedralGroup n} :
    x ∈ dihedralAllReflections n ↔ ∃ i : ZMod n, DihedralGroup.sr i = x := Iff.rfl

theorem sr_mem_dihedralAllReflections {n : ℕ} (i : ZMod n) :
    DihedralGroup.sr i ∈ dihedralAllReflections n := ⟨i, rfl⟩

theorem r_notMem_dihedralAllReflections {n : ℕ} (i : ZMod n) :
    DihedralGroup.r i ∉ dihedralAllReflections n := by rintro ⟨_, h⟩; cases h

/-- $C_2 = \{\mathrm{sr}(0), \mathrm{sr}(1)\}$ is an inverse-closed generating set for
`DihedralGroup n`. -/
theorem isInvClosedGenSet_dihedralGenSetC2 (n : ℕ) : IsInvClosedGenSet (dihedralGenSetC2 n) := by
  have hr1 : (DihedralGroup.r 1 : DihedralGroup n) ∈ Subgroup.closure (dihedralGenSetC2 n) := by
    have hmul : (DihedralGroup.sr 0 : DihedralGroup n) * DihedralGroup.sr 1 =
        DihedralGroup.r 1 := by rw [DihedralGroup.sr_mul_sr, sub_zero]
    rw [← hmul]; exact Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inl rfl))
      (Subgroup.subset_closure (Or.inr rfl))
  refine ⟨⟨⟨DihedralGroup.sr 0, Or.inl rfl⟩, ?_, ?_⟩, ?_⟩
  · rintro (h | h) <;> cases h
  · rintro c (rfl | rfl)
    exacts [Or.inl (DihedralGroup.inv_sr 0), Or.inr (DihedralGroup.inv_sr 1)]
  · rw [eq_top_iff]; rintro (i | i) _
    · have hi : (DihedralGroup.r i : DihedralGroup n) =
          (DihedralGroup.r 1 : DihedralGroup n) ^ (ZMod.cast i : ℤ) := by
        rw [DihedralGroup.r_one_zpow, ZMod.intCast_zmod_cast]
      exact hi ▸ Subgroup.zpow_mem _ hr1 _
    · have hsr : (DihedralGroup.sr i : DihedralGroup n) =
          DihedralGroup.sr 0 * (DihedralGroup.r 1 : DihedralGroup n) ^ (ZMod.cast i : ℤ) := by
        rw [DihedralGroup.r_one_zpow, ZMod.intCast_zmod_cast, DihedralGroup.sr_mul_r, zero_add]
      exact hsr ▸ Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inl rfl))
        (Subgroup.zpow_mem _ hr1 _)

/-- The automorphism `dihedralAffAut n (-1) 1` (corresponding to $\tau_{n-1}\varphi$) swaps
`sr 0` and `sr 1`. -/
theorem dihedralAffAut_neg_one_one_swap_sr (n : ℕ) :
    dihedralAffAut n (-1) 1 (DihedralGroup.sr 0) = DihedralGroup.sr 1 ∧
      dihedralAffAut n (-1) 1 (DihedralGroup.sr 1) = DihedralGroup.sr 0 :=
  ⟨by simp, by simp [add_comm]⟩

/-- For $n \ge 3$, $\mathrm{Aut}(D_{2n}; C_2) = \langle \tau_{-1}\varphi \rangle$. -/
theorem autSetStab_dihedralGenSetC2 {n : ℕ} (hn : 3 ≤ n) :
    autSetStab (DihedralGroup n) (dihedralGenSetC2 n) =
      Subgroup.zpowers (dihedralAffAut n (-1) 1) := by
  set τ := dihedralAffAut n (-1) 1
  have hτ_mem : τ ∈ autSetStab (DihedralGroup n) (dihedralGenSetC2 n) := by
    rw [mem_autSetStab_iff]; ext x
    simp only [Set.mem_image, mem_dihedralGenSetC2_iff, exists_eq_or_imp, exists_eq_left,
      τ, dihedralAffAut_neg_one_one_swap_sr]; tauto
  refine le_antisymm (fun σ hσ ↦ ?_) (Subgroup.zpowers_le.mpr hτ_mem)
  obtain ⟨u, j, rfl⟩ := exists_dihedralAffAut hn σ
  have hsr0 : DihedralGroup.sr j ∈ dihedralGenSetC2 n := by
    simpa using apply_mem_of_mem_autSetStab hσ (Or.inl rfl : DihedralGroup.sr 0 ∈ _)
  have hsr1 : DihedralGroup.sr ((u : ZMod n) + j) ∈ dihedralGenSetC2 n := by
    simpa using apply_mem_of_mem_autSetStab hσ (Or.inr rfl : DihedralGroup.sr 1 ∈ _)
  rcases mem_dihedralGenSetC2_iff.mp hsr0 with hj0 | hj1
  · obtain rfl : j = 0 := DihedralGroup.sr.inj hj0
    rcases mem_dihedralGenSetC2_iff.mp hsr1 with hu0 | hu1
    · exact (unit_val_ne_zero_of_three_le hn u (by simpa using DihedralGroup.sr.inj hu0)).elim
    · obtain rfl : u = 1 := Units.ext (by simpa using DihedralGroup.sr.inj hu1)
      rw [dihedralAffAut_one]; exact (Subgroup.zpowers τ).one_mem
  · obtain rfl : j = 1 := DihedralGroup.sr.inj hj1
    rcases mem_dihedralGenSetC2_iff.mp hsr1 with hu0 | hu1
    · obtain rfl : u = -1 := Units.ext (eq_neg_of_add_eq_zero_left (DihedralGroup.sr.inj hu0))
      exact Subgroup.mem_zpowers τ
    · exact (unit_val_ne_zero_of_three_le hn u
        (by linear_combination DihedralGroup.sr.inj hu1)).elim

/-- For $n \ge 3$,
$\mathrm{Aut}(D_{2n}; C_2) \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$. -/
noncomputable def autSetStabDihedralGenSetC2MulEquiv {n : ℕ} (hn : 3 ≤ n) :
    autSetStab (DihedralGroup n) (dihedralGenSetC2 n) ≃* Multiplicative (ZMod 2) := by
  set τ := dihedralAffAut n (-1) 1
  have hne : τ ≠ 1 := by
    intro h1; have h01 : (0 : ZMod n) = 1 := DihedralGroup.sr.inj
      ((congrArg (fun σ ↦ σ (DihedralGroup.sr 0)) h1).symm.trans
        (dihedralAffAut_neg_one_one_swap_sr n).1)
    exact absurd (ZMod.one_eq_zero_iff.mp h01.symm) (by omega)
  have hsq : τ ^ 2 = 1 := by
    simp only [τ, sq, dihedralAffAut_mul, neg_mul_neg, one_mul, Units.val_neg, Units.val_one]; simp
  have hord : orderOf τ = 2 := orderOf_eq_prime hsq hne
  let f : Multiplicative (ZMod 2) →* Subgroup.zpowers τ :=
    { toFun := fun x ↦ ⟨τ ^ x.toAdd.val, ⟨(x.toAdd.val : ℤ), zpow_natCast τ _⟩⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y ↦ Subtype.ext (by
        change τ ^ (x.toAdd + y.toAdd).val = τ ^ x.toAdd.val * τ ^ y.toAdd.val
        calc τ ^ (x.toAdd + y.toAdd).val
            = τ ^ ((x.toAdd.val + y.toAdd.val) % 2) := by rw [ZMod.val_add]
          _ = τ ^ ((x.toAdd.val + y.toAdd.val) % orderOf τ) := by rw [hord]
          _ = τ ^ (x.toAdd.val + y.toAdd.val) := pow_mod_orderOf _ _
          _ = τ ^ x.toAdd.val * τ ^ y.toAdd.val := pow_add _ _ _) }
  refine (MulEquiv.subgroupCongr (autSetStab_dihedralGenSetC2 hn)).trans
    (MulEquiv.ofBijective f ⟨fun x y h ↦ ?_, fun ⟨g, k, hk⟩ ↦ ?_⟩).symm
  · have hpow : τ ^ x.toAdd.val = τ ^ y.toAdd.val := congrArg Subtype.val h
    have hx := ZMod.val_lt x.toAdd; have hy := ZMod.val_lt y.toAdd
    have hval : x.toAdd.val = y.toAdd.val := by
      by_contra hne_val
      rcases (by omega : (x.toAdd.val = 0 ∧ y.toAdd.val = 1) ∨
        (x.toAdd.val = 1 ∧ y.toAdd.val = 0)) with ⟨h0, h1⟩ | ⟨h1, h0⟩
      · rw [h0, h1, pow_zero, pow_one] at hpow; exact hne hpow.symm
      · rw [h0, h1, pow_zero, pow_one] at hpow; exact hne hpow
    exact Multiplicative.toAdd.injective (ZMod.val_injective 2 hval)
  · refine ⟨Multiplicative.ofAdd ((k % (2 : ℤ)).toNat : ZMod 2), Subtype.ext ?_⟩
    simp only [f, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    have hnn : 0 ≤ k % (2 : ℤ) := Int.emod_nonneg k (by omega)
    have hlt : k % (2 : ℤ) < 2 := Int.emod_lt_of_pos k (by omega)
    have hnat_lt : (k % (2 : ℤ)).toNat < 2 := by omega
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hnat_lt, ← zpow_natCast, Int.toNat_of_nonneg hnn, ← hk]
    have hmod_eq : k = 2 * (k / 2) + k % 2 := (Int.mul_ediv_add_emod k 2).symm
    conv_rhs => dsimp only; rw [hmod_eq, zpow_add, zpow_mul, zpow_ofNat, hsq, one_zpow, one_mul]

/-- $C_2 = \{\mathrm{sr}(0), \mathrm{sr}(1)\}$ is a transitive inverse-closed generating set for
`DihedralGroup n`. -/
theorem isTransitiveGenSet_dihedralGenSetC2 (n : ℕ) : IsTransitiveGenSet (dihedralGenSetC2 n) := by
  refine ⟨isInvClosedGenSet_dihedralGenSetC2 n, Or.inl fun c hc c' hc' ↦ ?_⟩
  have hτ_mem : dihedralAffAut n (-1) 1 ∈ autSetStab (DihedralGroup n) (dihedralGenSetC2 n) := by
    rw [mem_autSetStab_iff]; ext x
    simp only [Set.mem_image, mem_dihedralGenSetC2_iff, exists_eq_or_imp, exists_eq_left,
      dihedralAffAut_neg_one_one_swap_sr]; tauto
  rcases mem_dihedralGenSetC2_iff.mp hc with rfl | rfl <;>
    rcases mem_dihedralGenSetC2_iff.mp hc' with rfl | rfl
  · exact ⟨1, (autSetStab (DihedralGroup n) _).one_mem, rfl⟩
  · exact ⟨dihedralAffAut n (-1) 1, hτ_mem, (dihedralAffAut_neg_one_one_swap_sr n).1⟩
  · exact ⟨dihedralAffAut n (-1) 1, hτ_mem, (dihedralAffAut_neg_one_one_swap_sr n).2⟩
  · exact ⟨1, (autSetStab (DihedralGroup n) _).one_mem, rfl⟩

private lemma image_affAut_one_dihedralGenSetC2 (n : ℕ) (i : ZMod n) :
    dihedralAffAut n 1 i '' dihedralGenSetC2 n = dihedralPairSet n i := by
  ext x; simp only [Set.mem_image, mem_dihedralGenSetC2_iff, mem_dihedralPairSet_iff,
    exists_eq_or_imp, exists_eq_left, dihedralAffAut_sr, Units.val_one, one_mul, zero_add]
  exact ⟨fun h ↦ h.imp Eq.symm fun h2 ↦ h2.symm.trans (congrArg DihedralGroup.sr (add_comm _ _)),
    fun h ↦ h.imp Eq.symm fun h2 ↦ (congrArg DihedralGroup.sr (add_comm _ _)).trans h2.symm⟩

/-- For every $i \in \mathbb{N}$, $\varphi^i(C_2) = D_i = \{\mathrm{sr}(i), \mathrm{sr}(i+1)\}$. -/
theorem image_dihedralPhi_pow_dihedralGenSetC2 (n i : ℕ) :
    (dihedralPhi n ^ i) '' dihedralGenSetC2 n = dihedralPairSet n (i : ZMod n) := by
  rw [dihedralPhi_pow]; exact image_affAut_one_dihedralGenSetC2 n i

/-- Each two-reflection subset $D_i = \{\mathrm{sr}(i), \mathrm{sr}(i+1)\}$ is a transitive
inverse-closed generating set for `DihedralGroup n`. -/
theorem isTransitiveGenSet_dihedralPairSet (n : ℕ) (i : ZMod n) :
    IsTransitiveGenSet (dihedralPairSet n i) := by
  rw [← image_affAut_one_dihedralGenSetC2 n i]
  exact (isTransitiveGenSet_dihedralGenSetC2 n).image_mulEquiv (dihedralAffAut n 1 i)

private lemma sr_ne_sr_add_one {n : ℕ} (hn : 3 ≤ n) (i : ZMod n) :
    (DihedralGroup.sr i : DihedralGroup n) ≠ DihedralGroup.sr (i + 1) := by
  intro h; have h1 : (1 : ZMod n) = 0 := by linear_combination -(DihedralGroup.sr.inj h)
  exact absurd (ZMod.one_eq_zero_iff.mp h1) (by omega)

/-- For $n \ge 3$, each subset $D_i$ has cardinality $2$. -/
theorem natCard_dihedralPairSet {n : ℕ} (hn : 3 ≤ n) (i : ZMod n) :
    Nat.card ↥(dihedralPairSet n i) = 2 := by
  have hfin : dihedralPairSet n i =
      (({DihedralGroup.sr i, DihedralGroup.sr (i + 1)} : Finset _) : Set _) := by
    simp [dihedralPairSet]
  rw [hfin, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  exact Finset.card_pair (sr_ne_sr_add_one hn i)

/-- For $n \ge 3$, the $n$ subsets $D_i$ ($i \in \mathbb{Z}/n\mathbb{Z}$) are pairwise distinct. -/
theorem dihedralPairSet_injective {n : ℕ} (hn : 3 ≤ n) :
    Function.Injective (dihedralPairSet n) := by
  intro i j hij
  rcases mem_dihedralPairSet_iff.mp (hij ▸ Or.inl rfl : DihedralGroup.sr i ∈ dihedralPairSet n j)
    with hi | hi
  · exact DihedralGroup.sr.inj hi
  · exfalso; have hi_eq : i = j + 1 := DihedralGroup.sr.inj hi
    rcases mem_dihedralPairSet_iff.mp
      (hij.symm ▸ Or.inl rfl : DihedralGroup.sr j ∈ dihedralPairSet n i) with hj | hj
    · rw [hi_eq] at hj; exact sr_ne_sr_add_one hn j hj
    · have h2 : (2 : ZMod n) = 0 := by
        have hjj := DihedralGroup.sr.inj hj; rw [hi_eq] at hjj; linear_combination -hjj
      have := Nat.le_of_dvd (by omega)
        ((ZMod.natCast_eq_zero_iff 2 n).mp (by exact_mod_cast h2))
      omega

/-- For $n \ge 3$, every reflection $\mathrm{sr}(j)$ lies in exactly two subsets $D_i$
(namely $i = j$ and $i = j - 1$). -/
theorem natCard_setOf_sr_mem_dihedralPairSet {n : ℕ} (hn : 3 ≤ n) (j : ZMod n) :
    Nat.card {i : ZMod n | DihedralGroup.sr j ∈ dihedralPairSet n i} = 2 := by
  have hset : {i : ZMod n | DihedralGroup.sr j ∈ dihedralPairSet n i} =
      (({j, j - 1} : Finset (ZMod n)) : Set (ZMod n)) := by
    ext i; simp only [Set.mem_ofPred_eq, mem_dihedralPairSet_iff, DihedralGroup.sr.injEq,
      Finset.coe_pair, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.imp Eq.symm (fun h2 : j = i + 1 ↦ eq_sub_of_add_eq h2.symm),
      fun h ↦ h.imp Eq.symm (fun h2 : i = j - 1 ↦ h2 ▸ (sub_add_cancel j 1).symm)⟩
  rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]; refine Finset.card_pair fun h ↦ ?_
  have h1 : (1 : ZMod n) = 0 := by linear_combination h
  exact absurd (ZMod.one_eq_zero_iff.mp h1) (by omega)

/-- The set $C'$ of all reflections in `DihedralGroup n` is an inverse-closed generating set. -/
theorem isInvClosedGenSet_dihedralAllReflections (n : ℕ) :
    IsInvClosedGenSet (dihedralAllReflections n) := by
  have hsub : dihedralGenSetC2 n ⊆ dihedralAllReflections n := by
    rintro x (rfl | rfl) <;> exact sr_mem_dihedralAllReflections _
  refine ⟨⟨⟨DihedralGroup.sr 0, sr_mem_dihedralAllReflections 0⟩, ?_, ?_⟩, ?_⟩
  · rintro ⟨_, h⟩; cases h
  · rintro _ ⟨i, rfl⟩; exact ⟨i, DihedralGroup.inv_sr i⟩
  exact eq_top_iff.mpr
    ((isInvClosedGenSet_dihedralGenSetC2 n).closure_eq_top ▸ Subgroup.closure_mono hsub)

/-- All reflections in `DihedralGroup n` form a single $\mathrm{Aut}(D_{2n})$-orbit. -/
theorem dihedralAllReflections_single_mulAut_orbit (n : ℕ) :
    ∀ x ∈ dihedralAllReflections n, ∀ y ∈ dihedralAllReflections n,
      ∃ σ : MulAut (DihedralGroup n), σ x = y := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact ⟨dihedralAffAut n 1 (j - i), by simp⟩

/-- For $n \ge 3$, $\mathrm{Aut}(D_{2n}; C') = \mathrm{Aut}(D_{2n})$. -/
theorem autSetStab_dihedralAllReflections {n : ℕ} (hn : 3 ≤ n) :
    autSetStab (DihedralGroup n) (dihedralAllReflections n) = ⊤ := by
  rw [eq_top_iff]; intro σ _; obtain ⟨u, j, rfl⟩ := exists_dihedralAffAut hn σ
  rw [mem_autSetStab_iff]; ext x
  simp only [Set.mem_image, mem_dihedralAllReflections_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨(u : ZMod n) * i + j, by simp⟩
  · rintro ⟨k, rfl⟩
    refine ⟨DihedralGroup.sr (((u⁻¹ : (ZMod n)ˣ) : ZMod n) * (k - j)), ⟨_, rfl⟩, ?_⟩
    simp only [dihedralAffAut_sr, DihedralGroup.sr.injEq]
    linear_combination (k - j) * Units.mul_inv u

/-- The set $C'$ of all reflections is a transitive inverse-closed generating set for
`DihedralGroup n`. -/
theorem isTransitiveGenSet_dihedralAllReflections (n : ℕ) :
    IsTransitiveGenSet (dihedralAllReflections n) := by
  refine ⟨isInvClosedGenSet_dihedralAllReflections n, Or.inl ?_⟩; rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  refine ⟨dihedralAffAut n 1 (j - i), ?_, by simp⟩
  rw [mem_autSetStab_iff]; ext x; simp only [Set.mem_image, mem_dihedralAllReflections_iff]
  exact ⟨fun ⟨_, ⟨k, rfl⟩, hkx⟩ ↦ ⟨k + (j - i), by simp [← hkx, dihedralAffAut_sr]⟩,
    fun ⟨k, hkx⟩ ↦ ⟨DihedralGroup.sr (k - (j - i)), ⟨k - (j - i), rfl⟩,
      by simp [← hkx, dihedralAffAut_sr]⟩⟩

/-- The set $C'$ of all reflections in `DihedralGroup n` has cardinality $n$. -/
theorem natCard_dihedralAllReflections (n : ℕ) : Nat.card ↥(dihedralAllReflections n) = n := by
  rw [dihedralAllReflections_def, Nat.card_congr (Equiv.ofInjective _
    (fun _ _ h ↦ DihedralGroup.sr.inj h : Function.Injective (@DihedralGroup.sr n))).symm,
    Nat.card_zmod]

private def cycleToDihedral (n : ℕ) (m : Fin (2 * n)) : DihedralGroup n :=
  if m.val % 2 = 0 then DihedralGroup.r (-(m.val / 2 : ℕ))
  else DihedralGroup.sr (-(m.val / 2 : ℕ))

private def dihedralToCycle (n : ℕ) [NeZero n] : DihedralGroup n → Fin (2 * n)
  | .r i => ⟨2 * (-i).val, by have := ZMod.val_lt (-i); omega⟩
  | .sr i => ⟨2 * (-i).val + 1, by have := ZMod.val_lt (-i); omega⟩

private def cycleEquivDihedral {n : ℕ} (hn : 3 ≤ n) : Fin (2 * n) ≃ DihedralGroup n := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨cycleToDihedral n, dihedralToCycle n, fun m ↦ ?_, fun g ↦ ?_⟩
  · dsimp only [cycleToDihedral, dihedralToCycle]; split_ifs with hmod
    · ext; dsimp only
      rw [neg_neg, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := m.isLt; omega)]; omega
    · ext; dsimp only
      rw [neg_neg, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := m.isLt; omega)]; omega
  · rcases g with i | i
    · dsimp only [dihedralToCycle, cycleToDihedral]
      rw [ite_eq_left_iff.mpr (by omega), Nat.mul_div_right _ zero_lt_two,
        ZMod.natCast_zmod_val, neg_neg]
    · dsimp only [dihedralToCycle, cycleToDihedral]; rw [ite_eq_right_iff.mpr (by omega)]
      have hdiv : (2 * (-i).val + 1) / 2 = (-i).val := by omega
      rw [hdiv, ZMod.natCast_zmod_val, neg_neg]

private lemma fin_sub_one_val {m : ℕ} [NeZero m] (hm : 2 ≤ m) (x : Fin m) :
    (x - 1).val = if x.val = 0 then m - 1 else x.val - 1 := by
  have h1 : (1 : Fin m).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < m)
  rw [Fin.val_sub, h1]; split_ifs with h0
  · simp [h0, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
  · have hx := x.isLt; have heq : m - 1 + x.val = m + (x.val - 1) := by omega
    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : x.val - 1 < m)]

private lemma fin_add_one_val {m : ℕ} [NeZero m] (hm : 2 ≤ m) (x : Fin m) :
    (x + 1).val = if x.val + 1 = m then 0 else x.val + 1 := by
  have h1 : (1 : Fin m).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < m)
  rw [Fin.val_add, h1]; split_ifs with htop
  · rw [htop, Nat.mod_self]
  · have hx := x.isLt; rw [Nat.mod_eq_of_lt (by omega : x.val + 1 < m)]

private lemma sr_zero_mul_cycleToDihedral {n : ℕ} (hn : 3 ≤ n) [NeZero (2 * n)] (m : Fin (2 * n)) :
    DihedralGroup.sr 0 * cycleToDihedral n m =
      if m.val % 2 = 0 then cycleToDihedral n (m + 1) else cycleToDihedral n (m - 1) := by
  have hm_lt := m.isLt; have hsub := fin_sub_one_val (by omega : 2 ≤ 2 * n) m
  have hadd := fin_add_one_val (by omega : 2 ≤ 2 * n) m
  split_ifs at hsub hadd with h0 htop <;> dsimp only [cycleToDihedral] <;>
    split_ifs with hmod hadd_mod hsub_mod <;> try omega
  · have hdiv : (m + 1).val / 2 = m.val / 2 := by omega
    rw [DihedralGroup.sr_mul_r, zero_add, hdiv]
  · have hdiv : (m - 1).val / 2 = m.val / 2 := by omega
    rw [DihedralGroup.sr_mul_sr, sub_zero, hdiv]
  · have hdiv : (m + 1).val / 2 = m.val / 2 := by omega
    rw [DihedralGroup.sr_mul_r, zero_add, hdiv]
  · have hdiv : (m - 1).val / 2 = m.val / 2 := by omega
    rw [DihedralGroup.sr_mul_sr, sub_zero, hdiv]

private lemma sr_one_mul_cycleToDihedral {n : ℕ} (hn : 3 ≤ n) [NeZero (2 * n)] (m : Fin (2 * n)) :
    DihedralGroup.sr 1 * cycleToDihedral n m =
      if m.val % 2 = 0 then cycleToDihedral n (m - 1) else cycleToDihedral n (m + 1) := by
  have hm_lt := m.isLt; have hsub := fin_sub_one_val (by omega : 2 ≤ 2 * n) m
  have hadd := fin_add_one_val (by omega : 2 ≤ 2 * n) m
  split_ifs at hsub hadd with h0 htop <;> dsimp only [cycleToDihedral] <;>
    split_ifs with hmod hsub_mod hadd_mod <;> try omega
  · simp only [DihedralGroup.sr_mul_r, DihedralGroup.sr.injEq]
    have hdiv0 : m.val / 2 = 0 := by omega
    have hdiv1 : (m - 1).val / 2 = n - 1 := by omega
    rw [hdiv0, hdiv1, Nat.cast_zero, neg_zero, add_zero, Nat.cast_sub (by omega),
      ZMod.natCast_self, zero_sub, Nat.cast_one, neg_neg]
  · simp only [DihedralGroup.sr_mul_sr, DihedralGroup.r.injEq]
    have hdiv0 : (m + 1).val / 2 = 0 := by omega
    have hdiv1 : m.val / 2 = n - 1 := by omega
    rw [hdiv0, hdiv1, Nat.cast_zero, neg_zero, Nat.cast_sub (by omega), ZMod.natCast_self,
      zero_sub, Nat.cast_one, neg_neg, sub_self]
  · simp only [DihedralGroup.sr_mul_r, DihedralGroup.sr.injEq]
    have hdiv1 : (m - 1).val / 2 = m.val / 2 - 1 := by omega
    rw [hdiv1, Nat.cast_sub (by omega), Nat.cast_one]; ring
  · simp only [DihedralGroup.sr_mul_sr, DihedralGroup.r.injEq]
    have hdiv1 : (m + 1).val / 2 = m.val / 2 + 1 := by omega
    rw [hdiv1, Nat.cast_add, Nat.cast_one]; ring

private lemma cycleGraph_adj_iff_eq_sub_or_add {N : ℕ} (m₁ m₂ : Fin (N + 3)) :
    (SimpleGraph.cycleGraph (N + 3)).Adj m₁ m₂ ↔ m₂ = m₁ - 1 ∨ m₂ = m₁ + 1 := by
  rw [SimpleGraph.cycleGraph_adj]
  refine ⟨fun h ↦ h.imp (fun h1 ↦ ?_) (fun h2 ↦ ?_),
    fun h ↦ h.imp (fun h1 ↦ by rw [h1, sub_sub_self]) (fun h2 ↦ by rw [h2, add_sub_cancel_left])⟩
  · calc m₂ = m₁ - (m₁ - m₂) := (sub_sub_self m₁ m₂).symm
      _ = m₁ - 1 := by rw [h1]
  · calc m₂ = (m₂ - m₁) + m₁ := (sub_add_cancel m₂ m₁).symm
      _ = 1 + m₁ := by rw [h2]
      _ = m₁ + 1 := add_comm 1 m₁

private lemma cycleGraph_adj_iff_of_eq {m N : ℕ} [NeZero m] (h : m = N + 3) (m₁ m₂ : Fin m) :
    (SimpleGraph.cycleGraph m).Adj m₁ m₂ ↔ m₂ = m₁ - 1 ∨ m₂ = m₁ + 1 := by
  subst h; exact cycleGraph_adj_iff_eq_sub_or_add m₁ m₂

private lemma cycleGraph_two_mul_adj_iff {n : ℕ} (hn : 3 ≤ n) [NeZero (2 * n)]
    (m₁ m₂ : Fin (2 * n)) :
    (SimpleGraph.cycleGraph (2 * n)).Adj m₁ m₂ ↔ m₂ = m₁ - 1 ∨ m₂ = m₁ + 1 :=
  cycleGraph_adj_iff_of_eq (by omega : 2 * n = (2 * n - 3) + 3) m₁ m₂

/-- For $n \ge 3$, $\mathrm{Cay}(D_{2n}; D_i) \simeq_g C_{2n}$
(the cycle graph on $2n$ vertices). -/
def cayleyGraphDihedralPairSetIsoCycle {n : ℕ} (hn : 3 ≤ n) (i : ZMod n) :
    cayleyGraph (DihedralGroup n) (dihedralPairSet n i) ≃g SimpleGraph.cycleGraph (2 * n) := by
  have : NeZero (2 * n) := ⟨by omega⟩; have hiso0 : SimpleGraph.cycleGraph (2 * n) ≃g
      cayleyGraph (DihedralGroup n) (dihedralGenSetC2 n) :=
    { toEquiv := cycleEquivDihedral hn
      map_rel_iff' {m₁ m₂} := by
        change (cayleyGraph (DihedralGroup n) (dihedralGenSetC2 n)).Adj
          (cycleToDihedral n m₁) (cycleToDihedral n m₂) ↔
          (SimpleGraph.cycleGraph (2 * n)).Adj m₁ m₂
        rw [cayleyGraph_adj_iff_rev_mul_inv_mem
            (isInvClosedGenSet_dihedralGenSetC2 n).isInvClosedSet,
          mem_dihedralGenSetC2_iff, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul,
          sr_zero_mul_cycleToDihedral hn m₁, sr_one_mul_cycleToDihedral hn m₁]
        have hinj : Function.Injective (cycleToDihedral n) := (cycleEquivDihedral hn).injective
        have hstep : (cycleToDihedral n m₂ = (if m₁.val % 2 = 0 then cycleToDihedral n (m₁ + 1)
               else cycleToDihedral n (m₁ - 1)) ∨
            cycleToDihedral n m₂ =
              (if m₁.val % 2 = 0 then cycleToDihedral n (m₁ - 1)
               else cycleToDihedral n (m₁ + 1))) ↔ m₂ = m₁ - 1 ∨ m₂ = m₁ + 1 := by
          by_cases hmod : m₁.val % 2 = 0
          · simp only [hmod, ↓reduceIte, hinj.eq_iff, or_comm]
          · simp only [hmod, ↓reduceIte, hinj.eq_iff]
        rw [hstep, cycleGraph_two_mul_adj_iff hn] }
  rw [← image_affAut_one_dihedralGenSetC2 n i]
  exact ((MulEquiv.rightCayleyIso (dihedralAffAut n 1 i) (dihedralGenSetC2 n)).symm.trans
    hiso0.symm)

/-- $\mathrm{Cay}(D_{2n}; C') \simeq_g K_{n, n}$ (complete bipartite graph with parts indexed by
$\mathbb{Z}/n\mathbb{Z}$). -/
def cayleyGraphDihedralAllReflectionsIsoCompleteBipartite (n : ℕ) :
    cayleyGraph (DihedralGroup n) (dihedralAllReflections n) ≃g
      completeBipartiteGraph (ZMod n) (ZMod n) where
  toEquiv := DihedralGroup.equivSum
  map_rel_iff' {u v} := by
    rw [cayleyGraph_adj_iff_rev_mul_inv_mem
      (isInvClosedGenSet_dihedralAllReflections n).isInvClosedSet]
    rcases u with i | i <;> rcases v with j | j <;>
      simp [DihedralGroup.equivSum, completeBipartiteGraph]

/-- For $n \ge 3$, $\mathrm{Cay}(D_{2n}; C') \simeq_g K_{n, n}$ on `Fin n ⊕ Fin n`. -/
def cayleyGraphDihedralAllReflectionsIsoCompleteBipartiteFin {n : ℕ} (hn : 3 ≤ n) :
    cayleyGraph (DihedralGroup n) (dihedralAllReflections n) ≃g
      completeBipartiteGraph (Fin n) (Fin n) :=
  have : NeZero n := ⟨by omega⟩
  (cayleyGraphDihedralAllReflectionsIsoCompleteBipartite n).trans
    (SimpleGraph.completeBipartiteGraphCongr
      (ZMod.finEquiv n).toEquiv.symm (ZMod.finEquiv n).toEquiv.symm)

end DihedralTransitiveExamples

/-! ### 3. Structural Classification of Transitive Generating Sets for Dihedral Groups -/

section DihedralTransitiveClassification

private lemma zmod_intCast_eq_iff_dvd {n : ℕ} (a b : ℤ) :
    (a : ZMod n) = (b : ZMod n) ↔ (n : ℤ) ∣ a - b :=
  (ZMod.intCast_eq_intCast_iff_dvd_sub a b n).trans dvd_sub_comm

private lemma int_emod_eq_iff_dvd (a b : ℤ) (r : ℕ) :
    a % (r : ℤ) = b % (r : ℤ) ↔ (r : ℤ) ∣ a - b :=
  Int.emod_eq_emod_iff_emod_sub_eq_zero.trans
    ⟨Int.dvd_of_emod_eq_zero, Int.emod_eq_zero_of_dvd⟩

/-- Every transitive inverse-closed generating set $C$ of `DihedralGroup n` consists entirely of
reflections, and $\mathrm{Aut}(D_{2n}; C)$ acts transitively on $C$. -/
theorem subset_dihedralAllReflections_and_autSetStab_transitive {n : ℕ} (hn : 3 ≤ n)
    {C : Set (DihedralGroup n)} (hC : IsTransitiveGenSet C) :
    C ⊆ dihedralAllReflections n ∧
      ∀ c ∈ C, ∀ c' ∈ C, ∃ σ ∈ autSetStab (DihedralGroup n) C, σ c = c' := by
  have hhas_sr : ∃ i₀ : ZMod n, DihedralGroup.sr i₀ ∈ C := by
    by_contra! hno
    have hsub : C ⊆ (TauCeti.dihedralRotations n : Set (DihedralGroup n)) := fun c hc ↦ by
      rcases c with i | i
      · exact TauCeti.r_mem_dihedralRotations i
      · exact (hno i hc).elim
    have htop := (Subgroup.closure_le _).mpr hsub; rw [hC.closure_eq_top] at htop
    exact TauCeti.sr_notMem_dihedralRotations 0 (htop (Subgroup.mem_top _))
  obtain ⟨i₀, hi₀⟩ := hhas_sr
  have hsub_refl : C ⊆ dihedralAllReflections n := by
    intro c hc; obtain ⟨σ, _, hEq | hEq⟩ :=
      (isTransitiveGenSet_iff_forall_exists_eq_or_inv.mp hC).2 (DihedralGroup.sr i₀) hi₀ c hc <;>
      obtain ⟨u, j, rfl⟩ := exists_dihedralAffAut hn σ <;> rcases c with k | k
    · simp at hEq
    · exact sr_mem_dihedralAllReflections k
    · rw [DihedralGroup.inv_sr] at hEq; simp at hEq
    · exact sr_mem_dihedralAllReflections k
  refine ⟨hsub_refl, fun c hc c' hc' ↦ ?_⟩; obtain ⟨σ, hσ, hEq | hEq⟩ :=
    (isTransitiveGenSet_iff_forall_exists_eq_or_inv.mp hC).2 c' hc' c hc
  · exact ⟨σ, hσ, hEq⟩
  · obtain ⟨k, rfl⟩ := hsub_refl hc'; rw [DihedralGroup.inv_sr] at hEq; exact ⟨σ, hσ, hEq⟩

theorem subset_dihedralAllReflections_of_isTransitiveGenSet {n : ℕ} (hn : 3 ≤ n)
    {C : Set (DihedralGroup n)} (hC : IsTransitiveGenSet C) : C ⊆ dihedralAllReflections n :=
  (subset_dihedralAllReflections_and_autSetStab_transitive hn hC).1

theorem autSetStab_transitive_of_isTransitiveGenSet {n : ℕ} (hn : 3 ≤ n)
    {C : Set (DihedralGroup n)} (hC : IsTransitiveGenSet C) :
    ∀ c ∈ C, ∀ c' ∈ C, ∃ σ ∈ autSetStab (DihedralGroup n) C, σ c = c' :=
  (subset_dihedralAllReflections_and_autSetStab_transitive hn hC).2

/-- Any automorphism fixing a generating set $C$ pointwise is the identity. -/
theorem eq_one_of_mem_autSetStab_of_fix_genSet {n : ℕ} {C : Set (DihedralGroup n)}
    (hGen : Subgroup.closure C = ⊤) {σ : MulAut (DihedralGroup n)}
    (hfix : ∀ c ∈ C, σ c = c) : σ = 1 := by
  ext x; suffices ∀ y ∈ Subgroup.closure C, σ y = y from this x (hGen ▸ Subgroup.mem_top x)
  intro y hy; induction hy using Subgroup.closure_induction with
  | mem c hc => exact hfix c hc | one => exact map_one σ
  | mul _ _ _ _ iha ihb => rw [map_mul, iha, ihb] | inv _ _ iha => rw [map_inv, iha]

/-- For $n \ge 3$ and any $C \subseteq D_{2n}$, there exists a unique divisor $r \mid n$ ($r \ge 1$)
such that $\mathrm{Aut}(D_{2n}; C) \cap \langle \varphi \rangle = \langle \varphi^r \rangle$. -/
theorem existsUnique_dihedralTransDivisor {n : ℕ} (hn : 3 ≤ n) (C : Set (DihedralGroup n)) :
    ∃! r : ℕ, 1 ≤ r ∧ r ∣ n ∧
      autSetStab (DihedralGroup n) C ⊓ dihedralPhiSubgroup n =
        Subgroup.zpowers (dihedralPhi n ^ r) := by
  have : NeZero n := ⟨by omega⟩
  have hex : ∃ m, 1 ≤ m ∧ dihedralPhi n ^ m ∈ autSetStab (DihedralGroup n) C := ⟨n, by omega, by
    rw [dihedralPhi_pow, ZMod.natCast_self, dihedralAffAut_one]
    exact (autSetStab (DihedralGroup n) C).one_mem⟩
  classical
  let r : ℕ := Nat.find hex
  have hr_spec : 1 ≤ r ∧ dihedralPhi n ^ r ∈ autSetStab (DihedralGroup n) C := Nat.find_spec hex
  have hr_min : ∀ m, 1 ≤ m → dihedralPhi n ^ m ∈ autSetStab (DihedralGroup n) C → r ≤ m :=
    fun m hm1 hm ↦ Nat.find_min' hex ⟨hm1, hm⟩
  have hmem_iff : ∀ k : ℤ, dihedralPhi n ^ k ∈ autSetStab (DihedralGroup n) C ↔ (r : ℤ) ∣ k := by
    intro k; refine ⟨fun hk ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
    · have hpow_r : dihedralPhi n ^ ((r : ℤ) * (k / (r : ℤ))) ∈
          autSetStab (DihedralGroup n) C := by
        rw [zpow_mul, zpow_natCast]; exact (autSetStab (DihedralGroup n) C).zpow_mem hr_spec.2 _
      have heq : dihedralPhi n ^ (k % (r : ℤ)) =
          (dihedralPhi n ^ ((r : ℤ) * (k / (r : ℤ))))⁻¹ * dihedralPhi n ^ k := by
        rw [← zpow_neg, ← zpow_add]
        exact congrArg (dihedralPhi n ^ ·) (by have := Int.mul_ediv_add_emod k r; omega)
      have hmod_mem : dihedralPhi n ^ (k % (r : ℤ)) ∈ autSetStab (DihedralGroup n) C :=
        heq ▸ (autSetStab (DihedralGroup n) C).mul_mem
          ((autSetStab (DihedralGroup n) C).inv_mem hpow_r) hk
      have hnonneg : 0 ≤ k % (r : ℤ) := Int.emod_nonneg k (by omega)
      have hlt : k % (r : ℤ) < (r : ℤ) := Int.emod_lt_of_pos k (by omega)
      set m : ℕ := (k % (r : ℤ)).toNat
      have hm_cast : (m : ℤ) = k % (r : ℤ) := Int.toNat_of_nonneg hnonneg
      by_cases hm0 : m = 0
      · exact Int.dvd_of_emod_eq_zero (by rw [← hm_cast, hm0, Nat.cast_zero])
      · have hm_pow : dihedralPhi n ^ m ∈ autSetStab (DihedralGroup n) C := by
          rw [← zpow_natCast, hm_cast]; exact hmod_mem
        have := hr_min m (by omega) hm_pow; omega
    · rw [hq, zpow_mul, zpow_natCast]; exact (autSetStab (DihedralGroup n) C).zpow_mem hr_spec.2 q
  have hrn : r ∣ n := Int.ofNat_dvd.mp ((hmem_iff n).mp (by
    rw [zpow_natCast, dihedralPhi_pow, ZMod.natCast_self, dihedralAffAut_one]
    exact (autSetStab (DihedralGroup n) C).one_mem))
  have heq : autSetStab (DihedralGroup n) C ⊓ dihedralPhiSubgroup n =
      Subgroup.zpowers (dihedralPhi n ^ r) := by
    ext σ; rw [Subgroup.mem_inf, dihedralPhiSubgroup_def, Subgroup.mem_zpowers_iff,
      Subgroup.mem_zpowers_iff]
    refine ⟨fun ⟨hσC, k, hk⟩ ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
    · obtain ⟨q, hq⟩ := (hmem_iff k).mp (hk ▸ hσC)
      exact ⟨q, by rw [← hk, hq, ← zpow_natCast, ← zpow_mul]⟩
    · refine ⟨?_, (r : ℤ) * q, by rw [zpow_mul, zpow_natCast, hq]⟩
      rw [← hq, ← zpow_natCast, ← zpow_mul]; exact (hmem_iff ((r : ℤ) * q)).mpr ⟨q, rfl⟩
  refine ⟨r, ⟨hr_spec.1, hrn, heq⟩, fun r' ⟨hr'1, hr'n, heq'⟩ ↦ ?_⟩
  obtain ⟨q₁, hq₁⟩ := Subgroup.mem_zpowers_iff.mp
    (heq ▸ heq'.symm ▸ Subgroup.mem_zpowers (dihedralPhi n ^ r') :
      dihedralPhi n ^ (r' : ℤ) ∈ Subgroup.zpowers (dihedralPhi n ^ r))
  obtain ⟨q₂, hq₂⟩ := Subgroup.mem_zpowers_iff.mp
    (heq' ▸ heq.symm ▸ Subgroup.mem_zpowers (dihedralPhi n ^ r) :
      dihedralPhi n ^ (r : ℤ) ∈ Subgroup.zpowers (dihedralPhi n ^ r'))
  rw [← zpow_natCast, ← zpow_mul, dihedralPhi_zpow, dihedralPhi_zpow, dihedralAffAut_eq_iff] at hq₁
  rw [← zpow_natCast, ← zpow_mul, dihedralPhi_zpow, dihedralPhi_zpow, dihedralAffAut_eq_iff] at hq₂
  have hdvd₁ := (zmod_intCast_eq_iff_dvd (n := n) ((r : ℤ) * q₁) (r' : ℤ)).mp hq₁.2
  have hdvd₂ := (zmod_intCast_eq_iff_dvd (n := n) ((r' : ℤ) * q₂) (r : ℤ)).mp hq₂.2
  exact Nat.dvd_antisymm (Int.ofNat_dvd.mp (by
      simpa using dvd_sub (dvd_mul_right (r' : ℤ) q₂) (dvd_trans (Int.ofNat_dvd.mpr hr'n) hdvd₂)))
    (Int.ofNat_dvd.mp (by
      simpa using dvd_sub (dvd_mul_right (r : ℤ) q₁) (dvd_trans (Int.ofNat_dvd.mpr hrn) hdvd₁)))

/-- The canonical divisor $r \mid n$ such that
$\mathrm{Aut}(D_{2n}; C) \cap \langle \varphi \rangle = \langle \varphi^r \rangle$ ($n \ge 3$). -/
noncomputable def dihedralTransDivisor (n : ℕ) (C : Set (DihedralGroup n)) : ℕ :=
  if hn : 3 ≤ n then (existsUnique_dihedralTransDivisor hn C).choose else 1

theorem dihedralTransDivisor_spec {n : ℕ} (hn : 3 ≤ n) (C : Set (DihedralGroup n)) :
    1 ≤ dihedralTransDivisor n C ∧ dihedralTransDivisor n C ∣ n ∧
      autSetStab (DihedralGroup n) C ⊓ dihedralPhiSubgroup n =
        Subgroup.zpowers (dihedralPhi n ^ dihedralTransDivisor n C) := by
  unfold dihedralTransDivisor; split_ifs
  exact (existsUnique_dihedralTransDivisor hn C).choose_spec.1

theorem dihedralTransDivisor_eq_of_spec {n r : ℕ} (hn : 3 ≤ n) {C : Set (DihedralGroup n)}
    (hr1 : 1 ≤ r) (hrn : r ∣ n)
    (heq : autSetStab (DihedralGroup n) C ⊓ dihedralPhiSubgroup n =
      Subgroup.zpowers (dihedralPhi n ^ r)) : dihedralTransDivisor n C = r := by
  unfold dihedralTransDivisor; split_ifs
  exact ((existsUnique_dihedralTransDivisor hn C).choose_spec.2 r ⟨hr1, hrn, heq⟩).symm

/-- Replacing $C$ by $\sigma(C)$ for $\sigma \in \mathrm{Aut}(D_{2n})$ preserves
`dihedralTransDivisor n C`. -/
theorem dihedralTransDivisor_image_mulAut {n : ℕ} (hn : 3 ≤ n)
    (σ : MulAut (DihedralGroup n)) (C : Set (DihedralGroup n)) :
    dihedralTransDivisor n (σ '' C) = dihedralTransDivisor n C := by
  have : NeZero n := ⟨by omega⟩; have hspec := dihedralTransDivisor_spec hn C
  refine dihedralTransDivisor_eq_of_spec hn hspec.1 hspec.2.1 ?_; rw [autSetStab_image_mulAut]
  have hnorm : (dihedralPhiSubgroup n).Normal := normal_dihedralPhiSubgroup hn
  obtain ⟨u, b, rfl⟩ := exists_dihedralAffAut hn σ; have hconj_zpow : ∀ (r : ℕ) (q : ℤ),
      MulAut.conj (dihedralAffAut n u b) ((dihedralPhi n ^ r) ^ q) =
        (dihedralPhi n ^ r) ^ ((u : ZMod n).val * q) := by
    intro r q; rw [MulAut.conj_apply, ← zpow_natCast, ← zpow_mul, ← zpow_mul, dihedralPhi_zpow,
      dihedralPhi_zpow, dihedralAffAut_conj_translation, dihedralAffAut_eq_iff]
    exact ⟨rfl, by push_cast; rw [ZMod.natCast_zmod_val]; ring⟩
  ext τ; simp only [Subgroup.mem_inf, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]; refine ⟨?_, ?_⟩
  · rintro ⟨⟨α, hα, rfl⟩, hφ⟩
    have hαφ : α ∈ dihedralPhiSubgroup n := by
      have hconj := hnorm.conj_mem _ hφ (dihedralAffAut n u b)⁻¹
      have heq : (dihedralAffAut n u b)⁻¹ * MulAut.conj (dihedralAffAut n u b) α *
          ((dihedralAffAut n u b)⁻¹)⁻¹ = α := by
        simp only [MulAut.conj_apply, inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel,
          mul_one]
      rwa [heq] at hconj
    obtain ⟨q, hq⟩ := Subgroup.mem_zpowers_iff.mp (by rw [← hspec.2.2]; exact ⟨hα, hαφ⟩)
    rw [← hq, hconj_zpow]; exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _
  · intro hφ
    have hφ' : τ ∈ autSetStab (DihedralGroup n) C ⊓ dihedralPhiSubgroup n := by
      rw [hspec.2.2]; exact hφ
    obtain ⟨q, hq⟩ := Subgroup.mem_zpowers_iff.mp hφ
    set α := (dihedralPhi n ^ dihedralTransDivisor n C) ^ (((u⁻¹ : (ZMod n)ˣ) : ZMod n).val * q)
    have hconj_back : MulAut.conj (dihedralAffAut n u b) α = τ := by
      rw [← hq, hconj_zpow, ← zpow_natCast, ← zpow_mul, ← zpow_mul, dihedralPhi_zpow,
        dihedralPhi_zpow, dihedralAffAut_eq_iff]
      refine ⟨rfl, ?_⟩; push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      linear_combination (dihedralTransDivisor n C : ZMod n) * (q : ZMod n) * Units.mul_inv u
    have hm : α ∈ autSetStab (DihedralGroup n) C ⊓ dihedralPhiSubgroup n := by
      rw [hspec.2.2]; exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _
    exact ⟨⟨α, hm.1, hconj_back⟩, hφ'.2⟩

/-- The rotation subgroup $\langle a^r \rangle \le D_{2n}$. -/
def dihedralRotPowSubgroup (n r : ℕ) : Subgroup (DihedralGroup n) :=
  Subgroup.zpowers (DihedralGroup.r (r : ZMod n))
theorem dihedralRotPowSubgroup_def (n r : ℕ) :
    dihedralRotPowSubgroup n r = Subgroup.zpowers (DihedralGroup.r (r : ZMod n)) := (rfl)

@[simp, grind =] theorem mem_dihedralRotPowSubgroup_iff {n r : ℕ} {x : DihedralGroup n} :
    x ∈ dihedralRotPowSubgroup n r ↔ ∃ m : ℤ, DihedralGroup.r (m • (r : ZMod n)) = x := by
  rw [dihedralRotPowSubgroup_def, Subgroup.mem_zpowers_iff]
  exact exists_congr fun m ↦ by rw [DihedralGroup.r_zpow, mul_comm, zsmul_eq_mul]

/-- The reflection coset $ba^i \langle a^r \rangle \subseteq D_{2n}$. -/
def dihedralReflCoset (n r i : ℕ) : Set (DihedralGroup n) :=
  (DihedralGroup.sr (i : ZMod n) * ·) '' (dihedralRotPowSubgroup n r : Set _)
theorem dihedralReflCoset_def (n r i : ℕ) : dihedralReflCoset n r i =
    (DihedralGroup.sr (i : ZMod n) * ·) '' (dihedralRotPowSubgroup n r : Set _) := (rfl)

theorem mem_dihedralReflCoset_iff {n r i : ℕ} {x : DihedralGroup n} :
    x ∈ dihedralReflCoset n r i ↔
      ∃ m : ℤ, x = DihedralGroup.sr ((i : ZMod n) + m • (r : ZMod n)) := by
  rw [dihedralReflCoset_def, Set.mem_image]; refine ⟨fun ⟨g, hg, hgx⟩ ↦ ?_, fun ⟨m, hx⟩ ↦ ?_⟩
  · obtain ⟨m, rfl⟩ := mem_dihedralRotPowSubgroup_iff.mp hg
    exact ⟨m, hgx.symm.trans (DihedralGroup.sr_mul_r _ _)⟩
  · exact ⟨DihedralGroup.r (m • (r : ZMod n)), mem_dihedralRotPowSubgroup_iff.mpr ⟨m, rfl⟩,
      hx.symm ▸ DihedralGroup.sr_mul_r _ _⟩

theorem sr_mem_dihedralReflCoset_iff_modEq {n r i : ℕ} [NeZero n] (hrn : r ∣ n)
    (z : ZMod n) : DihedralGroup.sr z ∈ dihedralReflCoset n r i ↔ z.val % r = i % r := by
  rw [mem_dihedralReflCoset_iff]; refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun hmod ↦ ?_⟩
  · have hz : z = (i : ZMod n) + m • (r : ZMod n) := DihedralGroup.sr.inj hm
    have hcast : (((z.val : ℤ) : ZMod n)) = (((i : ℤ) + m * (r : ℤ) : ℤ) : ZMod n) := by
      push_cast; rw [ZMod.natCast_zmod_val, hz, zsmul_eq_mul]
    have h1 := dvd_trans (Int.ofNat_dvd.mpr hrn) ((zmod_intCast_eq_iff_dvd _ _).mp hcast)
    have h2 : (z.val : ℤ) - (i : ℤ) = ((z.val : ℤ) - ((i : ℤ) + m * (r : ℤ))) + (r : ℤ) * m := by
      ring
    exact_mod_cast (int_emod_eq_iff_dvd (z.val : ℤ) (i : ℤ) r).mpr
      (h2 ▸ dvd_add h1 (dvd_mul_right _ _))
  · obtain ⟨m, hm⟩ := (int_emod_eq_iff_dvd (z.val : ℤ) (i : ℤ) r).mp (by exact_mod_cast hmod)
    refine ⟨m, ?_⟩; rw [DihedralGroup.sr.injEq, ← ZMod.natCast_zmod_val z]
    have hcast : (((z.val : ℤ) : ZMod n)) = (((i : ℤ) + (r : ℤ) * m : ℤ) : ZMod n) :=
      congrArg (Int.cast : ℤ → ZMod n) (by omega)
    push_cast at hcast; rw [hcast, zsmul_eq_mul, mul_comm]

theorem pairwiseDisjoint_dihedralReflCoset {n r : ℕ} [NeZero n] (hrn : r ∣ n) :
    (Set.Iio r).PairwiseDisjoint (dihedralReflCoset n r) := by
  intro i hi j hj hij; rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
  obtain ⟨m, rfl⟩ := mem_dihedralReflCoset_iff.mp hxi
  have hi' := (sr_mem_dihedralReflCoset_iff_modEq hrn _).mp hxi
  have hj' := (sr_mem_dihedralReflCoset_iff_modEq hrn _).mp hxj
  rw [Nat.mod_eq_of_lt hi] at hi'; rw [Nat.mod_eq_of_lt hj] at hj'; exact hij (hi'.symm.trans hj')

private def srAngle {n : ℕ} : DihedralGroup n → ZMod n
  | .r _ => 0
  | .sr z => z

private def reflCosetEquiv {n r : ℕ} (hn : 1 ≤ n) (hr1 : 1 ≤ r) (hrn : r ∣ n) (i : ℕ) :
    Fin (n / r) ≃ ↥(dihedralReflCoset n r i) := by
  have : NeZero n := ⟨by omega⟩
  refine
    { toFun := fun t ↦ ⟨DihedralGroup.sr ((i : ZMod n) + ((t.val * r : ℕ) : ZMod n)),
        mem_dihedralReflCoset_iff.mpr
          ⟨(t.val : ℤ), by rw [Nat.cast_mul, zsmul_eq_mul]; push_cast; rfl⟩⟩
      invFun := fun x ↦ ⟨(srAngle x.1 - (i : ZMod n)).val / r,
        Nat.div_lt_of_lt_mul (by rw [mul_comm, Nat.div_mul_cancel hrn]; exact ZMod.val_lt _)⟩
      left_inv := fun t ↦ ?_
      right_inv := fun ⟨x, hx⟩ ↦ ?_ }
  · ext; dsimp only [srAngle]
    have hlt : t.val * r < n := by
      have hmul : t.val * r < (n / r) * r := (Nat.mul_lt_mul_right (by omega)).mpr t.isLt
      rwa [Nat.div_mul_cancel hrn] at hmul
    rw [add_sub_cancel_left, ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
      Nat.mul_div_cancel _ (by omega)]
  · obtain ⟨m, rfl⟩ := mem_dihedralReflCoset_iff.mp hx
    ext; dsimp only [srAngle, DihedralGroup.sr.injEq]; rw [add_sub_cancel_left]
    set z : ZMod n := m • (r : ZMod n)
    have hr_dvd_z : r ∣ z.val := Int.ofNat_dvd.mp (by
      have hcast : (((z.val : ℤ) : ZMod n)) = (((m * (r : ℤ) : ℤ) : ZMod n)) := by
        push_cast; rw [ZMod.natCast_zmod_val]; dsimp only [z]; rw [zsmul_eq_mul]
      have h1 := dvd_trans (Int.ofNat_dvd.mpr hrn) ((zmod_intCast_eq_iff_dvd _ _).mp hcast)
      have h2 : (z.val : ℤ) = ((z.val : ℤ) - m * (r : ℤ)) + (r : ℤ) * m := by ring
      rw [h2]; exact dvd_add h1 (dvd_mul_right _ _))
    rw [Nat.div_mul_cancel hr_dvd_z, ZMod.natCast_zmod_val]

theorem natCard_dihedralReflCoset {n r : ℕ} (hn : 1 ≤ n) (hr1 : 1 ≤ r) (hrn : r ∣ n) (i : ℕ) :
    Nat.card ↥(dihedralReflCoset n r i) = n / r := by
  rw [Nat.card_congr (reflCosetEquiv hn hr1 hrn i).symm, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem dihedralPhi_pow_image_dihedralReflCoset (n r i : ℕ) :
    (dihedralPhi n ^ r) '' dihedralReflCoset n r i = dihedralReflCoset n r i := by
  ext x; simp only [Set.mem_image, mem_dihedralReflCoset_iff]
  exact ⟨fun ⟨_, ⟨m, rfl⟩, hmy⟩ ↦ ⟨m + 1, by
      rw [← hmy, dihedralPhi_pow_sr, DihedralGroup.sr.injEq, add_smul, one_smul, add_assoc]⟩,
    fun ⟨m, hmx⟩ ↦ ⟨DihedralGroup.sr ((i : ZMod n) + (m - 1) • (r : ZMod n)), ⟨m - 1, rfl⟩,
      by rw [hmx, dihedralPhi_pow_sr, DihedralGroup.sr.injEq, sub_smul, one_smul]; abel⟩⟩

theorem dihedralAffAut_image_dihedralReflCoset {n r : ℕ} (hn : 1 ≤ n) (u : (ZMod n)ˣ)
    (j : ZMod n) (i : ℕ) :
    dihedralAffAut n u j '' dihedralReflCoset n r i =
      dihedralReflCoset n r ((u : ZMod n) * (i : ZMod n) + j).val := by
  have : NeZero n := ⟨by omega⟩
  ext x; simp only [Set.mem_image, mem_dihedralReflCoset_iff, ZMod.natCast_zmod_val]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
    exact ⟨(u : ZMod n).val * m, by
      rw [dihedralAffAut_sr, DihedralGroup.sr.injEq, mul_add, zsmul_eq_mul, zsmul_eq_mul,
        Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]; ring⟩
  · rintro ⟨m, rfl⟩
    refine ⟨DihedralGroup.sr ((i : ZMod n) + (((u⁻¹ : (ZMod n)ˣ) : ZMod n).val * m) • (r : ZMod n)),
      ⟨_, rfl⟩, ?_⟩
    rw [dihedralAffAut_sr, DihedralGroup.sr.injEq, mul_add, zsmul_eq_mul, zsmul_eq_mul,
      Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    linear_combination (m : ZMod n) * (r : ZMod n) * Units.mul_inv u

/-- The canonical index set $I \subseteq \{0, \dots, r - 1\}$ of cosets $ba^i \langle a^r \rangle$
contained in $C$. -/
noncomputable def dihedralTransIndexSet (n : ℕ) (C : Set (DihedralGroup n)) : Finset ℕ := by
  classical
  exact (Finset.range (dihedralTransDivisor n C)).filter fun i ↦ DihedralGroup.sr (i : ZMod n) ∈ C

private lemma mem_dihedralTransIndexSet_iff {n : ℕ} {C : Set (DihedralGroup n)} {i : ℕ} :
    i ∈ dihedralTransIndexSet n C ↔
      i < dihedralTransDivisor n C ∧ DihedralGroup.sr (i : ZMod n) ∈ C := by
  unfold dihedralTransIndexSet; simp

/-- Coset decomposition $C = \bigsqcup_{i \in I} ba^i \langle a^r \rangle$ and cardinality
$|C| = |I| \cdot (n / r)$ for any transitive generating set $C$ of $D_{2n}$. -/
theorem dihedral_transitiveGenSet_coset_decomp {n : ℕ} (hn : 3 ≤ n)
    {C : Set (DihedralGroup n)} (hC : IsTransitiveGenSet C) :
    let r := dihedralTransDivisor n C
    let I := dihedralTransIndexSet n C
    I.Nonempty ∧ (∀ i ∈ I, i < r) ∧
      C = ⋃ i ∈ (I : Set ℕ), dihedralReflCoset n r i ∧
      Nat.card ↥C = I.card * (n / r) ∧
      ∀ J : Finset ℕ, (∀ j ∈ J, j < r) →
        C = ⋃ j ∈ (J : Set ℕ), dihedralReflCoset n r j → J = I := by
  have : NeZero n := ⟨by omega⟩
  set r := dihedralTransDivisor n C; set I := dihedralTransIndexSet n C
  have hr := dihedralTransDivisor_spec hn C
  have hφr_mem := (Subgroup.mem_inf.mp (hr.2.2 ▸ Subgroup.mem_zpowers (dihedralPhi n ^ r))).1
  have hcoset_sub : ∀ i : ℕ, DihedralGroup.sr (i : ZMod n) ∈ C → dihedralReflCoset n r i ⊆ C := by
    intro i hi x hx; obtain ⟨m, rfl⟩ := mem_dihedralReflCoset_iff.mp hx
    have himg := apply_mem_of_mem_autSetStab
      ((autSetStab (DihedralGroup n) C).zpow_mem hφr_mem m) hi
    rwa [← zpow_natCast, ← zpow_mul, dihedralPhi_zpow_sr, Int.cast_mul, Int.cast_natCast,
      mul_comm, ← zsmul_eq_mul] at himg
  have hI_lt : ∀ i ∈ I, i < r := fun i hi ↦ (mem_dihedralTransIndexSet_iff.mp hi).1
  have hC_eq : C = ⋃ i ∈ (I : Set ℕ), dihedralReflCoset n r i := by
    ext x; simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop]
    refine ⟨fun hx ↦ ?_,
      fun ⟨i, hi, hxi⟩ ↦ hcoset_sub i (mem_dihedralTransIndexSet_iff.mp hi).2 hxi⟩
    obtain ⟨z, rfl⟩ := subset_dihedralAllReflections_of_isTransitiveGenSet hn hC hx
    have hz_coset : DihedralGroup.sr z ∈ dihedralReflCoset n r (z.val % r) :=
      (sr_mem_dihedralReflCoset_iff_modEq hr.2.1 z).mpr (Nat.mod_mod _ _).symm
    obtain ⟨m, hm⟩ := mem_dihedralReflCoset_iff.mp hz_coset
    have himg := apply_mem_of_mem_autSetStab
      ((autSetStab (DihedralGroup n) C).zpow_mem hφr_mem (-m)) hx
    rw [← zpow_natCast, ← zpow_mul, dihedralPhi_zpow_sr, DihedralGroup.sr.inj hm,
      zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_neg] at himg
    have hmem0 : DihedralGroup.sr ((z.val % r : ℕ) : ZMod n) ∈ C := by
      convert himg using 2; ring
    exact ⟨z.val % r, mem_dihedralTransIndexSet_iff.mpr ⟨Nat.mod_lt _ (by omega), hmem0⟩, hz_coset⟩
  have hI_ne : I.Nonempty := by
    obtain ⟨c, hc⟩ := hC.isInvClosedGenSet.nonempty
    obtain ⟨i, hi, _⟩ := Set.mem_iUnion₂.mp (hC_eq ▸ hc); exact ⟨i, hi⟩
  have hcard : Nat.card ↥C = I.card * (n / r) := by
    have hdisj := (pairwiseDisjoint_dihedralReflCoset hr.2.1).subset fun i hi ↦ hI_lt i hi
    have heq : (i : ↥I) × Fin (n / r) ≃ ↥C := Equiv.ofBijective
      (fun p ↦ ⟨(reflCosetEquiv (by omega) hr.1 hr.2.1 p.1.1 p.2).1,
        hC_eq.symm ▸ Set.mem_iUnion₂.mpr
          ⟨p.1.1, p.1.2, (reflCosetEquiv (by omega) hr.1 hr.2.1 p.1.1 p.2).2⟩⟩)
      ⟨fun ⟨⟨i, hi⟩, t₁⟩ ⟨⟨j, hj⟩, t₂⟩ h ↦ by
        have hval : (reflCosetEquiv (by omega) hr.1 hr.2.1 i t₁).1 =
            (reflCosetEquiv (by omega) hr.1 hr.2.1 j t₂).1 := congrArg Subtype.val h
        obtain rfl : i = j := by
          by_contra hne; exact Set.disjoint_left.mp (hdisj hi hj hne)
            (reflCosetEquiv (by omega) hr.1 hr.2.1 i t₁).2
            (hval ▸ (reflCosetEquiv (by omega) hr.1 hr.2.1 j t₂).2)
        exact Sigma.ext rfl (heq_of_eq ((reflCosetEquiv (by omega) hr.1 hr.2.1 i).injective
          (Subtype.ext hval))), fun ⟨x, hx⟩ ↦ by
        obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (hC_eq ▸ hx)
        obtain ⟨t, ht⟩ := (reflCosetEquiv (by omega) hr.1 hr.2.1 i).surjective ⟨x, hxi⟩
        have ht' := congrArg Subtype.val ht; exact ⟨⟨⟨i, hi⟩, t⟩, Subtype.ext ht'⟩⟩
    rw [Nat.card_congr heq.symm, Nat.card_sigma]; simp [Nat.card_eq_fintype_card]
  refine ⟨hI_ne, hI_lt, hC_eq, hcard, fun J hJ_lt hJ_eq ↦ ?_⟩; ext j
  refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
  · refine mem_dihedralTransIndexSet_iff.mpr ⟨hJ_lt j hj, ?_⟩
    rw [hJ_eq]; exact Set.mem_iUnion₂.mpr ⟨j, hj, mem_dihedralReflCoset_iff.mpr ⟨0, by simp⟩⟩
  · have hmem : DihedralGroup.sr (j : ZMod n) ∈ C := (mem_dihedralTransIndexSet_iff.mp hj).2
    rw [hJ_eq] at hmem; obtain ⟨k, hkJ, hxk⟩ := Set.mem_iUnion₂.mp hmem
    have hmod := (sr_mem_dihedralReflCoset_iff_modEq hr.2.1 (j : ZMod n)).mp hxk
    have hj_val : ((j : ZMod n)).val = j := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt
        (lt_of_lt_of_le (hI_lt j hj) (Nat.le_of_dvd (by omega) hr.2.1))]
    rw [hj_val, Nat.mod_eq_of_lt (hI_lt j hj), Nat.mod_eq_of_lt (hJ_lt k hkJ)] at hmod; rwa [hmod]

/-- The family $\mathcal{S} = \{ba^i \langle a^r \rangle \mid i \in I\}$ of reflection cosets
partitioning $C$. -/
def dihedralReflCosetFamily (n : ℕ) (C : Set (DihedralGroup n)) : Set (Set (DihedralGroup n)) :=
  {S : Set (DihedralGroup n) |
    ∃ i ∈ dihedralTransIndexSet n C, S = dihedralReflCoset n (dihedralTransDivisor n C) i}

theorem normal_dihedralPhiSubgroup_subgroupOf_autSetStab {n : ℕ} (hn : 3 ≤ n)
    (C : Set (DihedralGroup n)) :
    ((dihedralPhiSubgroup n).subgroupOf (autSetStab (DihedralGroup n) C)).Normal :=
  have := normal_dihedralPhiSubgroup hn
  Subgroup.normal_subgroupOf_of_le_normalizer (by rw [Subgroup.normalizer_eq_top]; exact le_top)

private lemma dihedralReflCoset_mod_eq (n r a : ℕ) :
    dihedralReflCoset n r a = dihedralReflCoset n r (a % r) := by
  ext x; simp only [mem_dihedralReflCoset_iff]
  have hdiv : (a : ZMod n) = ((a % r : ℕ) : ZMod n) +
      ((a / r : ℕ) : ZMod n) * (r : ZMod n) := by
    have := congrArg (Nat.cast : ℕ → ZMod n) (Nat.mod_add_div' a r).symm; simpa using this
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨m + (a / r : ℕ), ?_⟩, fun ⟨m, hm⟩ ↦ ⟨m - (a / r : ℕ), ?_⟩⟩
  · rw [hm, DihedralGroup.sr.injEq, hdiv, add_smul, natCast_zsmul, zsmul_eq_mul]; ring
  · rw [hm, DihedralGroup.sr.injEq, hdiv, sub_smul, natCast_zsmul, zsmul_eq_mul]; ring

private lemma dihedralPhi_pow_zpow_image_coset (n r i : ℕ) (q : ℤ) :
    ((dihedralPhi n ^ r) ^ q) '' dihedralReflCoset n r i = dihedralReflCoset n r i := by
  have hstep : ∀ q : ℤ, ((dihedralPhi n ^ r) ^ (q + 1)) '' dihedralReflCoset n r i =
        (dihedralPhi n ^ r) '' (((dihedralPhi n ^ r) ^ q) '' dihedralReflCoset n r i) := by
    intro q; ext x; simp only [Set.mem_image, add_comm q 1, zpow_add, zpow_one, MulAut.mul_apply]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨((dihedralPhi n ^ r) ^ q) y, ⟨y, hy, rfl⟩, hyx⟩,
      fun ⟨_, ⟨y, hy, rfl⟩, hyx⟩ ↦ ⟨y, hy, hyx⟩⟩
  induction q using Int.induction_on with
  | zero => simp
  | succ k ih => rw [hstep k, ih, dihedralPhi_pow_image_dihedralReflCoset]
  | pred k ih =>
    have h1 := hstep (-(k : ℤ) - 1)
    conv_lhs at h1 => rw [sub_add_cancel, ih, ← dihedralPhi_pow_image_dihedralReflCoset n r i]
    exact (Set.image_eq_image (dihedralPhi n ^ r).injective).mp h1.symm

/-- The quotient action of
$\mathrm{Aut}(D_{2n}; C) / (\mathrm{Aut}(D_{2n}; C) \cap \langle \varphi \rangle)$ on the coset
family $\mathcal{S} = \{ba^i \langle a^r \rangle \mid i \in I\}$. -/
@[instance_reducible]
def dihedralCosetQuotientAction {n : ℕ} (hn : 3 ≤ n) {C : Set (DihedralGroup n)}
    (hC : IsTransitiveGenSet C)
    [hN : ((dihedralPhiSubgroup n).subgroupOf (autSetStab (DihedralGroup n) C)).Normal] :
    MulAction (autSetStab (DihedralGroup n) C ⧸
      (dihedralPhiSubgroup n).subgroupOf (autSetStab (DihedralGroup n) C))
      (dihedralReflCosetFamily n C) :=
  have hr := dihedralTransDivisor_spec hn C
  have hact_mem : ∀ (σ : autSetStab (DihedralGroup n) C) (S : dihedralReflCosetFamily n C),
      σ.1 '' S.1 ∈ dihedralReflCosetFamily n C := by
    rintro σ ⟨_, i, hi, rfl⟩; have hd := dihedral_transitiveGenSet_coset_decomp hn hC
    obtain ⟨u, j, hσ⟩ := exists_dihedralAffAut hn σ.1
    set i' := ((u : ZMod n) * (i : ZMod n) + j).val
    have himg : σ.1 '' dihedralReflCoset n (dihedralTransDivisor n C) i =
        dihedralReflCoset n (dihedralTransDivisor n C) i' := by
      rw [← hσ]; exact dihedralAffAut_image_dihedralReflCoset (by omega) u j i
    have hcos_eq := dihedralReflCoset_mod_eq n (dihedralTransDivisor n C) i'
    have hsrc : DihedralGroup.sr ((i' % dihedralTransDivisor n C : ℕ) : ZMod n) ∈
        σ.1 '' dihedralReflCoset n (dihedralTransDivisor n C) i :=
      himg ▸ hcos_eq ▸ mem_dihedralReflCoset_iff.mpr ⟨0, by simp⟩
    obtain ⟨y, hy, hy_eq⟩ := hsrc
    have hmod_mem_C : DihedralGroup.sr ((i' % dihedralTransDivisor n C : ℕ) : ZMod n) ∈ C :=
      hy_eq ▸ apply_mem_of_mem_autSetStab σ.2 (hd.2.2.1.symm ▸ Set.mem_iUnion₂.mpr ⟨i, hi, hy⟩)
    exact ⟨i' % dihedralTransDivisor n C,
      mem_dihedralTransIndexSet_iff.mpr ⟨Nat.mod_lt _ (by have := hr.1; omega), hmod_mem_C⟩,
      himg.trans hcos_eq⟩
  have hker_fix : ∀ (σ : autSetStab (DihedralGroup n) C),
      σ ∈ (dihedralPhiSubgroup n).subgroupOf (autSetStab (DihedralGroup n) C) →
      ∀ (S : dihedralReflCosetFamily n C), σ.1 '' S.1 = S.1 := by
    rintro σ hσ ⟨S₀, i, hi, hS₀⟩
    obtain ⟨q, hq⟩ := Subgroup.mem_zpowers_iff.mp (by rw [← hr.2.2]; exact ⟨σ.2, hσ⟩)
    change σ.1 '' S₀ = S₀; rw [hS₀, ← hq]
    exact dihedralPhi_pow_zpow_image_coset n (dihedralTransDivisor n C) i q
  { smul := fun q S ↦ Quotient.liftOn' q (fun σ ↦ (⟨σ.1 '' S.1, hact_mem σ S⟩ :
      dihedralReflCosetFamily n C)) fun σ₁ σ₂ hrel ↦ by
        rw [QuotientGroup.leftRel_apply] at hrel; apply Subtype.ext; dsimp only
        have hcomp : σ₂.1 '' S.1 = σ₁.1 '' ((σ₁⁻¹ * σ₂).1 '' S.1) := by
          ext x; simp [MulAut.mul_apply]
        rw [hcomp, hker_fix (σ₁⁻¹ * σ₂) hrel S]
    one_smul := fun S ↦ Subtype.ext (Set.image_id S.1)
    mul_smul := fun q₁ q₂ S ↦ Quotient.inductionOn₂' q₁ q₂ fun σ₁ σ₂ ↦
      Subtype.ext (Set.image_comp σ₁.1 σ₂.1 S.1) }

/-- The quotient
$\mathrm{Aut}(D_{2n}; C) / (\mathrm{Aut}(D_{2n}; C) \cap \langle \varphi \rangle)$ acts
transitively on $\mathcal{S} = \{ba^i \langle a^r \rangle \mid i \in I\}$. -/
theorem isPretransitive_dihedralCosetQuotientAction {n : ℕ} (hn : 3 ≤ n)
    {C : Set (DihedralGroup n)} (hC : IsTransitiveGenSet C)
    [hN : ((dihedralPhiSubgroup n).subgroupOf (autSetStab (DihedralGroup n) C)).Normal] :
    @MulAction.IsPretransitive
      (autSetStab (DihedralGroup n) C ⧸
        (dihedralPhiSubgroup n).subgroupOf (autSetStab (DihedralGroup n) C))
      (dihedralReflCosetFamily n C)
      (dihedralCosetQuotientAction hn hC).toSMul := by
  refine @MulAction.IsPretransitive.mk _ _ (dihedralCosetQuotientAction hn hC).toSMul ?_
  rintro ⟨_, i₁, hi₁, rfl⟩ ⟨_, i₂, hi₂, rfl⟩
  obtain ⟨σ, hσ, heq⟩ := autSetStab_transitive_of_isTransitiveGenSet hn hC _
    (mem_dihedralTransIndexSet_iff.mp hi₁).2 _ (mem_dihedralTransIndexSet_iff.mp hi₂).2
  refine ⟨QuotientGroup.mk ⟨σ, hσ⟩, ?_⟩; have hd := dihedral_transitiveGenSet_coset_decomp hn hC
  have hr := dihedralTransDivisor_spec hn C; obtain ⟨u, j, hσ_aff⟩ := exists_dihedralAffAut hn σ
  have himg := hσ_aff ▸
    dihedralAffAut_image_dihedralReflCoset (r := dihedralTransDivisor n C) (by omega) u j i₁
  have hsr_in : DihedralGroup.sr (i₂ : ZMod n) ∈
      dihedralReflCoset n (dihedralTransDivisor n C) ((u : ZMod n) * (i₁ : ZMod n) + j).val := by
    rw [← himg]; exact ⟨DihedralGroup.sr (i₁ : ZMod n),
      mem_dihedralReflCoset_iff.mpr ⟨0, by simp⟩, heq⟩
  have : NeZero n := ⟨by omega⟩
  have hmod := (sr_mem_dihedralReflCoset_iff_modEq hr.2.1 (i₂ : ZMod n)).mp hsr_in
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt
      (lt_of_lt_of_le (hd.2.1 i₂ hi₂) (Nat.le_of_dvd (by omega) hr.2.1)),
    Nat.mod_eq_of_lt (hd.2.1 i₂ hi₂)] at hmod
  exact Subtype.ext (himg.trans ((dihedralReflCoset_mod_eq n _ _).trans (congrArg _ hmod.symm)))

/-- Up to $\mathrm{Aut}(D_{2n})$-equivalence, we may assume $b \in C$ (equivalently $0 \in I$). -/
theorem dihedral_transitiveGenSet_exists_aut_zero_mem {n : ℕ} (hn : 3 ≤ n)
    {C : Set (DihedralGroup n)} (hC : IsTransitiveGenSet C) :
    ∃ σ : MulAut (DihedralGroup n),
      IsTransitiveGenSet (σ '' C) ∧ DihedralGroup.sr 0 ∈ σ '' C ∧
        0 ∈ dihedralTransIndexSet n (σ '' C) ∧
        dihedralTransDivisor n (σ '' C) = dihedralTransDivisor n C := by
  obtain ⟨i, hi⟩ := (dihedral_transitiveGenSet_coset_decomp hn hC).1
  let σ := (dihedralPhi n ^ i)⁻¹
  have hr_eq := dihedralTransDivisor_image_mulAut hn σ C
  have hsr0 : DihedralGroup.sr 0 ∈ σ '' C :=
    ⟨DihedralGroup.sr (i : ZMod n), (mem_dihedralTransIndexSet_iff.mp hi).2,
      (dihedralPhi n ^ i).injective (by simp [σ])⟩
  exact ⟨σ, hC.image_mulEquiv σ, hsr0, mem_dihedralTransIndexSet_iff.mpr
      ⟨hr_eq ▸ (dihedralTransDivisor_spec hn C).1, by simpa using hsr0⟩, hr_eq⟩

private def dihedralHalfCosetSubgroup (n r : ℕ) : Subgroup (DihedralGroup n) where
  carrier := {g | ∃ m : ℤ, g = DihedralGroup.r (m • (r : ZMod n)) ∨
    g = DihedralGroup.sr (m • (r : ZMod n))}
  one_mem' := ⟨0, Or.inl (by simp)⟩
  mul_mem' := by
    rintro _ _ ⟨m₁, rfl | rfl⟩ ⟨m₂, rfl | rfl⟩
    exacts [⟨m₁ + m₂, Or.inl (by rw [DihedralGroup.r_mul_r, add_smul])⟩,
      ⟨m₂ - m₁, Or.inr (by rw [DihedralGroup.r_mul_sr, sub_smul])⟩,
      ⟨m₁ + m₂, Or.inr (by rw [DihedralGroup.sr_mul_r, add_smul])⟩,
      ⟨m₂ - m₁, Or.inl (by rw [DihedralGroup.sr_mul_sr, sub_smul])⟩]
  inv_mem' := by
    rintro _ ⟨m, rfl | rfl⟩
    · exact ⟨-m, Or.inl (by rw [DihedralGroup.inv_r, neg_smul])⟩
    · exact ⟨m, Or.inr (DihedralGroup.inv_sr _)⟩

private lemma eq_one_of_dihedralHalfCosetSubgroup_eq_top {n d : ℕ} (hdn : d ∣ n)
    (htop : dihedralHalfCosetSubgroup n d = ⊤) : d = 1 := by
  obtain ⟨m, hm | hm⟩ := (htop ▸ Subgroup.mem_top (DihedralGroup.r 1 : DihedralGroup n))
  · have h1_eq : (1 : ZMod n) = m • (d : ZMod n) := DihedralGroup.r.inj hm
    have hcast : (((m * (d : ℤ) : ℤ) : ZMod n)) = ((1 : ℤ) : ZMod n) := by
      push_cast; rw [zsmul_eq_mul] at h1_eq; exact h1_eq.symm
    have h1 := dvd_trans (Int.ofNat_dvd.mpr hdn) ((zmod_intCast_eq_iff_dvd _ _).mp hcast)
    exact Nat.dvd_one.mp (Int.ofNat_dvd.mp (by
      have h2 : ((1 : ℕ) : ℤ) = (d : ℤ) * m - (m * (d : ℤ) - 1) := by norm_num; ring
      rw [h2]; exact dvd_sub (dvd_mul_right _ _) h1))
  · cases hm

private lemma dvd_of_zmod_eq_and_dvd {n r : ℕ} (hrn : r ∣ n) (x y : ℤ)
    (hz : (x : ZMod n) = (y : ZMod n)) (hy : (r : ℤ) ∣ y) : (r : ℤ) ∣ x := by
  have h1 := dvd_trans (Int.ofNat_dvd.mpr hrn) ((zmod_intCast_eq_iff_dvd x y).mp hz)
  exact (sub_add_cancel x y) ▸ dvd_add h1 hy

/-- Classification of transitive generating sets with singleton index set $I = \{0\}$:
$r = 1$, $C = C'$ is the set of all reflections, and
$\mathrm{Aut}(D_{2n}; C) = \mathrm{Aut}(D_{2n})$. -/
theorem dihedral_transitiveGenSet_of_singleton_zero {n : ℕ} (hn : 3 ≤ n)
    {C : Set (DihedralGroup n)} (hC : IsTransitiveGenSet C)
    (hI : dihedralTransIndexSet n C = {0}) :
    dihedralTransDivisor n C = 1 ∧ C = dihedralAllReflections n ∧
      autSetStab (DihedralGroup n) C = ⊤ := by
  have hd := dihedral_transitiveGenSet_coset_decomp hn hC
  have hr := dihedralTransDivisor_spec hn C
  have hC_eq : C = dihedralReflCoset n (dihedralTransDivisor n C) 0 :=
    hd.2.2.1.trans (by rw [hI]; simp)
  have hC_sub : C ⊆ (dihedralHalfCosetSubgroup n (dihedralTransDivisor n C) : Set _) := by
    intro x hx; obtain ⟨m, rfl⟩ := mem_dihedralReflCoset_iff.mp (hC_eq ▸ hx)
    exact ⟨m, Or.inr (by simp)⟩
  have hr_eq_1 : dihedralTransDivisor n C = 1 := eq_one_of_dihedralHalfCosetSubgroup_eq_top hr.2.1
      (eq_top_iff.mpr (hC.closure_eq_top ▸ (Subgroup.closure_le _).mpr hC_sub))
  have hC_all : C = dihedralAllReflections n := by
    have : NeZero n := ⟨by omega⟩; rw [hC_eq, hr_eq_1]; ext x
    simp only [mem_dihedralReflCoset_iff, mem_dihedralAllReflections_iff, Nat.cast_zero,
      zero_add, Nat.cast_one, zsmul_one]
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨(m : ZMod n), hm.symm⟩, fun ⟨z, hz⟩ ↦ ⟨(z.val : ℤ), by simp [← hz]⟩⟩
  exact ⟨hr_eq_1, hC_all, hC_all ▸ autSetStab_dihedralAllReflections hn⟩

/-- Classification of transitive generating sets with two-element index set $I = \{0, i\}$
($0 < i < r$): $\gcd(i, r) = 1$, $C = b\langle a^r \rangle \cup ba^i \langle a^r \rangle$, and there
exists $1 \le k < n$ with $\gcd(k, n) = 1$ and $r \mid k + 1$ such that
$\langle \varphi^r, \tau_k \varphi^i \rangle \le \mathrm{Aut}(D_{2n}; C)$ acts transitively on $C$.
-/
theorem dihedral_transitiveGenSet_of_pair_zero {n : ℕ} (hn : 3 ≤ n)
    {C : Set (DihedralGroup n)} (hC : IsTransitiveGenSet C)
    {i : ℕ} (hi0 : 0 < i) (hir : i < dihedralTransDivisor n C)
    (hI : dihedralTransIndexSet n C = {0, i}) :
    let r := dihedralTransDivisor n C
    Nat.Coprime i r ∧ C = dihedralReflCoset n r 0 ∪ dihedralReflCoset n r i ∧
      ∃ (k : ℕ) (hk : Nat.Coprime k n), 1 ≤ k ∧ k < n ∧ r ∣ k + 1 ∧
        dihedralAffAut n (ZMod.unitOfCoprime k hk) (i : ZMod n) ∈ autSetStab (DihedralGroup n) C ∧
        Subgroup.closure ({dihedralPhi n ^ r,
          dihedralAffAut n (ZMod.unitOfCoprime k hk) (i : ZMod n)} :
            Set (MulAut (DihedralGroup n))) ≤ autSetStab (DihedralGroup n) C ∧
        ∀ c ∈ C, ∀ c' ∈ C,
          ∃ σ ∈ Subgroup.closure ({dihedralPhi n ^ r,
            dihedralAffAut n (ZMod.unitOfCoprime k hk) (i : ZMod n)} :
              Set (MulAut (DihedralGroup n))), σ c = c' := by
  have : NeZero n := ⟨by omega⟩
  set r := dihedralTransDivisor n C; have hr := dihedralTransDivisor_spec hn C
  have hd := dihedral_transitiveGenSet_coset_decomp hn hC
  have hC_eq : C = dihedralReflCoset n r 0 ∪ dihedralReflCoset n r i :=
    hd.2.2.1.trans (by rw [hI]; simp [r])
  have hC_sub_d : C ⊆ (dihedralHalfCosetSubgroup n (Nat.gcd i r) : Set (DihedralGroup n)) := by
    have hdvd_z : ∀ a : ℕ, Nat.gcd i r ∣ a →
        (a : ZMod n) = ((Nat.gcd i r : ℕ) : ZMod n) * ((a / Nat.gcd i r : ℕ) : ZMod n) :=
      fun a ha ↦ by
      have := congrArg (Nat.cast : ℕ → ZMod n) (Nat.mul_div_cancel' ha).symm; simpa using this
    rw [hC_eq]; rintro x (hx | hx) <;> obtain ⟨m, rfl⟩ := mem_dihedralReflCoset_iff.mp hx
    · refine ⟨m * ((r / Nat.gcd i r : ℕ) : ℤ), Or.inr ?_⟩
      rw [DihedralGroup.sr.injEq, hdvd_z r (Nat.gcd_dvd_right i r), zsmul_eq_mul, zsmul_eq_mul,
        Int.cast_mul, Int.cast_natCast]; simp; ring
    · refine ⟨((i / Nat.gcd i r : ℕ) : ℤ) + m * ((r / Nat.gcd i r : ℕ) : ℤ), Or.inr ?_⟩
      rw [DihedralGroup.sr.injEq, hdvd_z i (Nat.gcd_dvd_left i r),
        hdvd_z r (Nat.gcd_dvd_right i r), zsmul_eq_mul, zsmul_eq_mul, Int.cast_add,
        Int.cast_mul, Int.cast_natCast, Int.cast_natCast]; ring
  have hcop : Nat.Coprime i r := eq_one_of_dihedralHalfCosetSubgroup_eq_top
    (dvd_trans (Nat.gcd_dvd_right i r) hr.2.1)
    (eq_top_iff.mpr (hC.closure_eq_top ▸ (Subgroup.closure_le _).mpr hC_sub_d))
  have h0_mem : DihedralGroup.sr 0 ∈ C :=
    hC_eq.symm ▸ Or.inl (mem_dihedralReflCoset_iff.mpr ⟨0, by simp⟩)
  have hi_mem : DihedralGroup.sr (i : ZMod n) ∈ C :=
    hC_eq.symm ▸ Or.inr (mem_dihedralReflCoset_iff.mpr ⟨0, by simp⟩)
  obtain ⟨σ₀, hσ₀, hσ₀_map⟩ :=
    autSetStab_transitive_of_isTransitiveGenSet hn hC _ h0_mem _ hi_mem
  obtain ⟨u, j₀, rfl⟩ := exists_dihedralAffAut hn σ₀
  simp only [dihedralAffAut_sr, mul_zero, zero_add, DihedralGroup.sr.injEq] at hσ₀_map
  subst hσ₀_map
  have hmap_i := apply_mem_of_mem_autSetStab hσ₀ hi_mem
  rw [dihedralAffAut_sr, hC_eq] at hmap_i
  set k : ℕ := (u : ZMod n).val; have hk_cop : Nat.Coprime k n := ZMod.val_coe_unit_coprime u
  have hr_dvd_k1 : r ∣ k + 1 := hcop.symm.dvd_of_dvd_mul_right (by
    rcases hmap_i with h0 | hi'
    · have hmod := (sr_mem_dihedralReflCoset_iff_modEq hr.2.1 _).mp h0
      rw [Nat.zero_mod] at hmod; refine Int.ofNat_dvd.mp (dvd_of_zmod_eq_and_dvd hr.2.1 _ _ ?_
        (Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero hmod)))
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
    · exfalso; have hmod := (sr_mem_dihedralReflCoset_iff_modEq hr.2.1 _).mp hi'
      have hdvd_r := dvd_of_zmod_eq_and_dvd hr.2.1 ((k * i : ℕ) : ℤ)
        ((((u : ZMod n) * (i : ZMod n) + (i : ZMod n)).val : ℤ) - (i : ℤ))
        (by push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring)
        ((int_emod_eq_iff_dvd _ _ r).mp (by exact_mod_cast hmod))
      have hdvd_gcd : r ∣ Nat.gcd k n :=
        Nat.dvd_gcd (hcop.symm.dvd_of_dvd_mul_right (Int.ofNat_dvd.mp hdvd_r)) hr.2.1
      rw [hk_cop] at hdvd_gcd; have := Nat.dvd_one.mp hdvd_gcd; omega)
  have hk_ge : 1 ≤ k := by
    by_contra h0
    exact unit_val_ne_zero_of_three_le hn u (by
      rw [← ZMod.natCast_zmod_val (u : ZMod n)]; change (k : ZMod n) = 0
      simp [show k = 0 by omega])
  have hu_eq : ZMod.unitOfCoprime k hk_cop = u := Units.ext (by simp [k]); rw [← hu_eq] at hσ₀
  set τ := dihedralAffAut n (ZMod.unitOfCoprime k hk_cop) (i : ZMod n)
  set A₁ := Subgroup.closure ({dihedralPhi n ^ r, τ} : Set (MulAut (DihedralGroup n)))
  have hφr_mem := (Subgroup.mem_inf.mp (hr.2.2 ▸ Subgroup.mem_zpowers (dihedralPhi n ^ r))).1
  refine ⟨hcop, hC_eq, k, hk_cop, hk_ge, ZMod.val_lt _, hr_dvd_k1, hσ₀,
    (Subgroup.closure_le _).mpr (by rintro x (rfl | rfl) <;> assumption), fun c hc c' hc' ↦ ?_⟩
  suffices hfrom0 : ∀ y ∈ C, ∃ σ ∈ A₁, σ (DihedralGroup.sr 0) = y by
    obtain ⟨σ₁, hσ₁, h1⟩ := hfrom0 c hc; obtain ⟨σ₂, hσ₂, h2⟩ := hfrom0 c' hc'
    refine ⟨σ₂ * σ₁⁻¹, A₁.mul_mem hσ₂ (A₁.inv_mem hσ₁), ?_⟩
    rw [MulAut.mul_apply, ← h1, MulAut.inv_apply, MulEquiv.symm_apply_apply, h2]
  intro y hy; rw [hC_eq] at hy; rcases hy with hy0 | hyi
  · obtain ⟨m, rfl⟩ := mem_dihedralReflCoset_iff.mp hy0
    refine ⟨(dihedralPhi n ^ r) ^ m, A₁.zpow_mem (Subgroup.subset_closure (Or.inl rfl)) m, ?_⟩
    rw [← zpow_natCast, ← zpow_mul, dihedralPhi_zpow_sr, Int.cast_mul, Int.cast_natCast,
      mul_comm, zsmul_eq_mul]; simp
  · obtain ⟨m, rfl⟩ := mem_dihedralReflCoset_iff.mp hyi
    refine ⟨(dihedralPhi n ^ r) ^ m * τ, A₁.mul_mem
      (A₁.zpow_mem (Subgroup.subset_closure (Or.inl rfl)) m)
      (Subgroup.subset_closure (Or.inr rfl)), ?_⟩
    rw [MulAut.mul_apply, show τ (DihedralGroup.sr 0) = DihedralGroup.sr (i : ZMod n) by simp [τ],
      ← zpow_natCast, ← zpow_mul, dihedralPhi_zpow_sr, Int.cast_mul, Int.cast_natCast,
      mul_comm, zsmul_eq_mul]

/-- Classification of transitive generating sets with two-element index set $I = \{0, i\}$
when $r = n$: there exists $\sigma \in \mathrm{Aut}(D_{2n})$ such that
$\sigma(C) = C_2 = \{b, ba\}$,
$\mathrm{Aut}(D_{2n}; C) \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$, and
$\sigma \mathrm{Aut}(D_{2n}; C) \sigma^{-1} = \langle \tau_{-1}\varphi \rangle$. -/
theorem dihedral_transitiveGenSet_of_pair_zero_eq_n {n : ℕ} (hn : 3 ≤ n)
    {C : Set (DihedralGroup n)} (hC : IsTransitiveGenSet C)
    {i : ℕ} (hi0 : 0 < i) (hir : i < dihedralTransDivisor n C)
    (hI : dihedralTransIndexSet n C = {0, i})
    (hrn : dihedralTransDivisor n C = n) :
    ∃ σ : MulAut (DihedralGroup n),
      σ '' C = dihedralGenSetC2 n ∧
        Nonempty (autSetStab (DihedralGroup n) C ≃* Multiplicative (ZMod 2)) ∧
        (autSetStab (DihedralGroup n) C).map (MulAut.conj σ).toMonoidHom =
          Subgroup.zpowers (dihedralAffAut n (-1) 1) := by
  have : NeZero n := ⟨by omega⟩
  have hd := dihedral_transitiveGenSet_of_pair_zero hn hC hi0 hir hI
  have hcop : Nat.Coprime i n := hrn ▸ hd.1
  let uᵢ : (ZMod n)ˣ := ZMod.unitOfCoprime i hcop
  let σ : MulAut (DihedralGroup n) := dihedralTauUnit n uᵢ⁻¹
  have hC_pair : C = {DihedralGroup.sr 0, DihedralGroup.sr (i : ZMod n)} := by
    rw [hd.2.1, hrn]; ext x
    simp only [Set.mem_union, mem_dihedralReflCoset_iff, Nat.cast_zero, ZMod.natCast_self,
      smul_zero, add_zero, exists_const, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hσ_img : σ '' C = dihedralGenSetC2 n := by
    rw [hC_pair]; ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
      exists_eq_left, σ, dihedralTauUnit_sr, mul_zero, mem_dihedralGenSetC2_iff]
    have hmul : ((uᵢ⁻¹ : (ZMod n)ˣ) : ZMod n) * (i : ZMod n) = 1 := by
      change ((uᵢ⁻¹ : (ZMod n)ˣ) : ZMod n) * (uᵢ : ZMod n) = 1
      rw [mul_comm]; exact Units.mul_inv uᵢ
    rw [hmul]; exact ⟨fun h ↦ h.imp Eq.symm Eq.symm, fun h ↦ h.imp Eq.symm Eq.symm⟩
  have hconj_stab : (autSetStab (DihedralGroup n) C).map (MulAut.conj σ).toMonoidHom =
      Subgroup.zpowers (dihedralAffAut n (-1) 1) :=
    (autSetStab_image_mulAut σ C).symm.trans (hσ_img ▸ autSetStab_dihedralGenSetC2 hn)
  exact ⟨σ, hσ_img, ⟨(((Subgroup.equivMapOfInjective _ _ (MulAut.conj σ).injective).trans
    (MulEquiv.subgroupCongr hconj_stab)).trans ((MulEquiv.subgroupCongr
      (autSetStab_dihedralGenSetC2 hn)).symm.trans (autSetStabDihedralGenSetC2MulEquiv hn)))⟩,
    hconj_stab⟩

end DihedralTransitiveClassification

end Papers.arxiv_2102_10876

end
