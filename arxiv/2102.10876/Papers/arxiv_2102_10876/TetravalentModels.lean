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

public import Papers.arxiv_2102_10876.Dihedral
public import Mathlib.Data.Nat.ModEq

/-!
# Tetravalent Dihedral Connection Set Families and Congruence Identities

Definitions, basic cardinality and transitivity properties, and modular gcd identities for the
three families of four-element connection sets on `DihedralGroup n` studied in Subsection 4.1 of
Behnam Khosravi and Cheryl E. Praeger, *Normal edge-transitive Cayley graphs and Frattini-like
subgroups* (`arXiv:2102.10876v1`), formalized under standard Lean axioms.

## Main declarations

* **Talebi's first family (`ex:talebi`(a))**:
  `Papers.arxiv_2102_10876.IsTalebiFamilyAWitness`,
  `Papers.arxiv_2102_10876.dihedralTalebiASet`,
  `Papers.arxiv_2102_10876.IsTalebiFamilyASet`,
  `Papers.arxiv_2102_10876.natCard_dihedralTalebiASet`,
  `Papers.arxiv_2102_10876.isTransitiveGenSet_dihedralTalebiASet`.
* **Talebi's second family (`ex:talebi`(b))**:
  `Papers.arxiv_2102_10876.IsTalebiFamilyBWitness`,
  `Papers.arxiv_2102_10876.dihedralTalebiBSet`,
  `Papers.arxiv_2102_10876.IsTalebiFamilyBSet`,
  `Papers.arxiv_2102_10876.IsTalebiSet`,
  `Papers.arxiv_2102_10876.natCard_dihedralTalebiBSet`,
  `Papers.arxiv_2102_10876.isTransitiveGenSet_dihedralTalebiBSet`.
* **New Klein-four family (`ex:new`) and congruence consequences (`rem:talebi`)**:
  `Papers.arxiv_2102_10876.IsNewFamilyWitness`,
  `Papers.arxiv_2102_10876.dihedralNewSet`,
  `Papers.arxiv_2102_10876.IsNewFamilySet`,
  `Papers.arxiv_2102_10876.IsNewFamilyWitness.coprime_left`,
  `Papers.arxiv_2102_10876.IsNewFamilyWitness.coprime_right`,
  `Papers.arxiv_2102_10876.IsNewFamilyWitness.gcd_sub_ki`,
  `Papers.arxiv_2102_10876.IsNewFamilyWitness.gcd_sub_jk`,
  `Papers.arxiv_2102_10876.IsNewFamilyWitness.gcd_sub_ij`,
  `Papers.arxiv_2102_10876.natCard_dihedralNewSet`,
  `Papers.arxiv_2102_10876.isTransitiveGenSet_dihedralNewSet`.

## Source correspondence

Corresponds to `main.tex`:
* `` (Example 4.2, lines 614–621): `IsTalebiFamilyAWitness`, `dihedralTalebiASet`,
  `IsTalebiFamilyASet`, `IsTalebiFamilyBWitness`, `dihedralTalebiBSet`, `IsTalebiFamilyBSet`,
  `IsTalebiSet`.
* `` (Example 4.5, lines 700–712): `IsNewFamilyWitness`, `dihedralNewSet`,
  `IsNewFamilySet`.
* `` (Remark 4.6, lines 714–719): `IsNewFamilyWitness.coprime_left`,
  `IsNewFamilyWitness.coprime_right`, `IsNewFamilyWitness.modEq_j`, `IsNewFamilyWitness.modEq_i`,
  `IsNewFamilyWitness.ann_k`, `IsNewFamilyWitness.gcd_sub_ki`, `IsNewFamilyWitness.gcd_sub_jk`,
  `IsNewFamilyWitness.gcd_sub_ij`.
* Cardinality and transitivity parts of ``(a) and ``(a):
  `natCard_dihedralTalebiASet`, `isTransitiveGenSet_dihedralTalebiASet`,
  `natCard_dihedralTalebiBSet`, `isTransitiveGenSet_dihedralTalebiBSet`,
  `natCard_dihedralNewSet`, `isTransitiveGenSet_dihedralNewSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_10876

/-! ### 1. Four-Element Set Cardinality Helper -/

private lemma natCard_four_set {α : Type*} {x₀ x₁ x₂ x₃ : α}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h03 : x₀ ≠ x₃)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    Nat.card ↥({x₀, x₁, x₂, x₃} : Set α) = 4 := by
  classical
  have hcoe : ({x₀, x₁, x₂, x₃} : Set α) = ↑({x₀, x₁, x₂, x₃} : Finset α) := by simp
  rw [hcoe, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
    Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]

private lemma isInvClosedSet_of_subset_reflections {n : ℕ} {C : Set (DihedralGroup n)}
    (hne : C.Nonempty) (hsub : C ⊆ dihedralAllReflections n) : IsInvClosedSet C := by
  refine ⟨hne, fun h1 ↦ ?_, fun c hc ↦ ?_⟩
  · obtain ⟨z, hz⟩ := mem_dihedralAllReflections_iff.mp (hsub h1)
    exact absurd hz (by simp)
  · obtain ⟨z, rfl⟩ := mem_dihedralAllReflections_iff.mp (hsub hc)
    simpa using hc

/-! ### 2. Talebi's Two Families (`ex:talebi`) -/

/-- Parameter conditions for the first four-valent dihedral family: $n \ge 3$ and
$2 \le i \le n - 1$ with $\gcd(2i - 1, n) = 1$ and $2i(i - 1) \equiv 0 \pmod{n}$. -/
def IsTalebiFamilyAWitness (n i : ℕ) : Prop :=
  3 ≤ n ∧ 2 ≤ i ∧ i ≤ n - 1 ∧ Nat.Coprime (2 * i - 1) n ∧ 2 * i * (i - 1) ≡ 0 [MOD n]

theorem isTalebiFamilyAWitness_def (n i : ℕ) :
    IsTalebiFamilyAWitness n i =
      (3 ≤ n ∧ 2 ≤ i ∧ i ≤ n - 1 ∧ Nat.Coprime (2 * i - 1) n ∧ 2 * i * (i - 1) ≡ 0 [MOD n]) := rfl

@[simp, grind =] theorem isTalebiFamilyAWitness_iff {n i : ℕ} :
    IsTalebiFamilyAWitness n i ↔
      3 ≤ n ∧ 2 ≤ i ∧ i ≤ n - 1 ∧ Nat.Coprime (2 * i - 1) n ∧ 2 * i * (i - 1) ≡ 0 [MOD n] :=
  Iff.rfl

/-- The four-element reflection set $\{b, ba, ba^i, ba^{1 - i}\} \subseteq D_{2n}$. -/
def dihedralTalebiASet (n i : ℕ) : Set (DihedralGroup n) :=
  {DihedralGroup.sr 0, DihedralGroup.sr 1, DihedralGroup.sr (i : ZMod n),
    DihedralGroup.sr (1 - (i : ZMod n))}

theorem dihedralTalebiASet_def (n i : ℕ) :
    dihedralTalebiASet n i =
      {DihedralGroup.sr 0, DihedralGroup.sr 1, DihedralGroup.sr (i : ZMod n),
        DihedralGroup.sr (1 - (i : ZMod n))} := rfl

@[simp, grind =] theorem mem_dihedralTalebiASet_iff {n i : ℕ} {x : DihedralGroup n} :
    x ∈ dihedralTalebiASet n i ↔
      x = DihedralGroup.sr 0 ∨ x = DihedralGroup.sr 1 ∨
        x = DihedralGroup.sr (i : ZMod n) ∨ x = DihedralGroup.sr (1 - (i : ZMod n)) := by
  simp [dihedralTalebiASet]

/-- Predicate asserting that $C \subseteq D_{2n}$ arises in the first Talebi family. -/
def IsTalebiFamilyASet (n : ℕ) (C : Set (DihedralGroup n)) : Prop :=
  ∃ i : ℕ, IsTalebiFamilyAWitness n i ∧ C = dihedralTalebiASet n i

theorem isTalebiFamilyASet_def (n : ℕ) (C : Set (DihedralGroup n)) :
    IsTalebiFamilyASet n C = (∃ i : ℕ, IsTalebiFamilyAWitness n i ∧ C = dihedralTalebiASet n i) :=
  rfl

@[simp, grind =] theorem isTalebiFamilyASet_iff {n : ℕ} {C : Set (DihedralGroup n)} :
    IsTalebiFamilyASet n C ↔ ∃ i : ℕ, IsTalebiFamilyAWitness n i ∧ C = dihedralTalebiASet n i :=
  Iff.rfl

/-- Parameter conditions for the second four-valent dihedral family: $n \ge 3$ and
$1 \le k \le n - 2$ with $\gcd(k, n) = 1$ and $1 + k + k^2 + k^3 \equiv 0 \pmod{n}$. -/
def IsTalebiFamilyBWitness (n k : ℕ) : Prop :=
  3 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ Nat.Coprime k n ∧ 1 + k + k ^ 2 + k ^ 3 ≡ 0 [MOD n]

theorem isTalebiFamilyBWitness_def (n k : ℕ) :
    IsTalebiFamilyBWitness n k =
      (3 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ Nat.Coprime k n ∧ 1 + k + k ^ 2 + k ^ 3 ≡ 0 [MOD n]) := rfl

@[simp, grind =] theorem isTalebiFamilyBWitness_iff {n k : ℕ} :
    IsTalebiFamilyBWitness n k ↔
      3 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ Nat.Coprime k n ∧ 1 + k + k ^ 2 + k ^ 3 ≡ 0 [MOD n] :=
  Iff.rfl

/-- The four-element reflection set $\{b, ba, ba^{k+1}, ba^{k^2+k+1}\} \subseteq D_{2n}$. -/
def dihedralTalebiBSet (n k : ℕ) : Set (DihedralGroup n) :=
  {DihedralGroup.sr 0, DihedralGroup.sr 1, DihedralGroup.sr ((k + 1 : ℕ) : ZMod n),
    DihedralGroup.sr ((k ^ 2 + k + 1 : ℕ) : ZMod n)}

theorem dihedralTalebiBSet_def (n k : ℕ) :
    dihedralTalebiBSet n k =
      {DihedralGroup.sr 0, DihedralGroup.sr 1, DihedralGroup.sr ((k + 1 : ℕ) : ZMod n),
        DihedralGroup.sr ((k ^ 2 + k + 1 : ℕ) : ZMod n)} := rfl

@[simp, grind =] theorem mem_dihedralTalebiBSet_iff {n k : ℕ} {x : DihedralGroup n} :
    x ∈ dihedralTalebiBSet n k ↔
      x = DihedralGroup.sr 0 ∨ x = DihedralGroup.sr 1 ∨
        x = DihedralGroup.sr ((k + 1 : ℕ) : ZMod n) ∨
        x = DihedralGroup.sr ((k ^ 2 + k + 1 : ℕ) : ZMod n) := by
  simp [dihedralTalebiBSet]

/-- Predicate asserting that $C \subseteq D_{2n}$ arises in the second Talebi family. -/
def IsTalebiFamilyBSet (n : ℕ) (C : Set (DihedralGroup n)) : Prop :=
  ∃ k : ℕ, IsTalebiFamilyBWitness n k ∧ C = dihedralTalebiBSet n k

theorem isTalebiFamilyBSet_def (n : ℕ) (C : Set (DihedralGroup n)) :
    IsTalebiFamilyBSet n C = (∃ k : ℕ, IsTalebiFamilyBWitness n k ∧ C = dihedralTalebiBSet n k) :=
  rfl

@[simp, grind =] theorem isTalebiFamilyBSet_iff {n : ℕ} {C : Set (DihedralGroup n)} :
    IsTalebiFamilyBSet n C ↔ ∃ k : ℕ, IsTalebiFamilyBWitness n k ∧ C = dihedralTalebiBSet n k :=
  Iff.rfl

/-- Predicate asserting that $C \subseteq D_{2n}$ belongs to either of Talebi's two families. -/
def IsTalebiSet (n : ℕ) (C : Set (DihedralGroup n)) : Prop :=
  IsTalebiFamilyASet n C ∨ IsTalebiFamilyBSet n C

theorem isTalebiSet_def (n : ℕ) (C : Set (DihedralGroup n)) :
    IsTalebiSet n C = (IsTalebiFamilyASet n C ∨ IsTalebiFamilyBSet n C) := rfl

@[simp, grind =] theorem isTalebiSet_iff {n : ℕ} {C : Set (DihedralGroup n)} :
    IsTalebiSet n C ↔ IsTalebiFamilyASet n C ∨ IsTalebiFamilyBSet n C := Iff.rfl

private lemma zmod_natCast_ne_zero_of_bounds {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) :
    (m : ZMod n) ≠ 0 := by
  intro h0; have := (ZMod.natCast_eq_zero_iff m n).mp h0
  exact absurd (Nat.le_of_dvd (by omega) this) (by omega)

private lemma zmod_natCast_ne_one_of_bounds {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m < n) :
    (m : ZMod n) ≠ 1 := by
  intro h1
  have h0 : ((m - 1 : ℕ) : ZMod n) = 0 := by
    rw [Nat.cast_sub (by omega), h1, Nat.cast_one, sub_self]
  exact zmod_natCast_ne_zero_of_bounds (by omega) (by omega) h0

/-- Every set in the first Talebi family has cardinality $4$. -/
theorem natCard_dihedralTalebiASet {n i : ℕ} (h : IsTalebiFamilyAWitness n i) :
    Nat.card ↥(dihedralTalebiASet n i) = 4 := by
  rcases h with ⟨hn, hi2, hin1, hcop, _⟩
  have hin : i < n := by omega
  have h1_ne_0 : (1 : ZMod n) ≠ 0 := by
    simpa using zmod_natCast_ne_zero_of_bounds (n := n) (m := 1) (by omega) (by omega)
  have hi_ne_0 : (i : ZMod n) ≠ 0 := zmod_natCast_ne_zero_of_bounds (by omega) hin
  have hi_ne_1 : (i : ZMod n) ≠ 1 := zmod_natCast_ne_one_of_bounds hi2 hin
  have h1i_eq : 1 - (i : ZMod n) = ((n + 1 - i : ℕ) : ZMod n) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  have h1i_ne_0 : 1 - (i : ZMod n) ≠ 0 := by
    rw [h1i_eq]; exact zmod_natCast_ne_zero_of_bounds (by omega) (by omega)
  have h1i_ne_1 : 1 - (i : ZMod n) ≠ 1 := by
    rw [h1i_eq]; exact zmod_natCast_ne_one_of_bounds (by omega) (by omega)
  have hi_ne_1i : (i : ZMod n) ≠ 1 - (i : ZMod n) := by
    intro heq
    have h2i1 : ((2 * i - 1 : ℕ) : ZMod n) = 0 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_two, Nat.cast_one]
      linear_combination heq
    have hdvd : n ∣ 2 * i - 1 := (ZMod.natCast_eq_zero_iff (2 * i - 1) n).mp h2i1
    have hd1 : n ∣ 1 := by
      have hg : n ∣ Nat.gcd (2 * i - 1) n := Nat.dvd_gcd hdvd dvd_rfl
      rwa [hcop.gcd_eq_one] at hg
    have := Nat.le_of_dvd (by decide) hd1; omega
  exact natCard_four_set
    (fun h ↦ h1_ne_0 (DihedralGroup.sr.inj h).symm)
    (fun h ↦ hi_ne_0 (DihedralGroup.sr.inj h).symm)
    (fun h ↦ h1i_ne_0 (DihedralGroup.sr.inj h).symm)
    (fun h ↦ hi_ne_1 (DihedralGroup.sr.inj h).symm)
    (fun h ↦ h1i_ne_1 (DihedralGroup.sr.inj h).symm)
    (fun h ↦ hi_ne_1i (DihedralGroup.sr.inj h))

/-- Every set in the first Talebi family is a transitive inverse-closed generating set of
`DihedralGroup n`. -/
theorem isTransitiveGenSet_dihedralTalebiASet {n i : ℕ} (h : IsTalebiFamilyAWitness n i) :
    IsTransitiveGenSet (dihedralTalebiASet n i) := by
  rcases h with ⟨hn, hi2, hin1, hcop, hmod⟩
  have hsub_C2 : dihedralGenSetC2 n ⊆ dihedralTalebiASet n i := by
    intro x hx; rcases mem_dihedralGenSetC2_iff.mp hx with rfl | rfl <;> simp
  have hgen : Subgroup.closure (dihedralTalebiASet n i) = ⊤ :=
    top_le_iff.mp ((isInvClosedGenSet_dihedralGenSetC2 n).closure_eq_top ▸
      Subgroup.closure_mono hsub_C2)
  have hinv : IsInvClosedSet (dihedralTalebiASet n i) :=
    isInvClosedSet_of_subset_reflections ⟨DihedralGroup.sr 0, by simp⟩
      (by rintro _ (rfl | rfl | rfl | rfl) <;> exact sr_mem_dihedralAllReflections _)
  have h2i_zmod : (2 : ZMod n) * (i : ZMod n) * ((i : ZMod n) - 1) = 0 := by
    have hdvd : n ∣ 2 * i * (i - 1) := Nat.modEq_zero_iff_dvd.mp hmod
    have h0 : ((2 * i * (i - 1) : ℕ) : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff _ n).mpr hdvd
    rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_two, Nat.cast_one] at h0
  let α : MulAut (DihedralGroup n) := dihedralAffAut n (-1) 1
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime (2 * i - 1) hcop
  have hu_val : (u : ZMod n) = 2 * (i : ZMod n) - 1 := by
    change ((2 * i - 1 : ℕ) : ZMod n) = 2 * (i : ZMod n) - 1
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_two, Nat.cast_one]
  let β : MulAut (DihedralGroup n) := dihedralAffAut n u (1 - (i : ZMod n))
  have hα0 : α (DihedralGroup.sr 0) = DihedralGroup.sr 1 := by simp [α]
  have hα1 : α (DihedralGroup.sr 1) = DihedralGroup.sr 0 := by simp [α]
  have hαi : α (DihedralGroup.sr (i : ZMod n)) = DihedralGroup.sr (1 - (i : ZMod n)) := by
    simp [α]; ring
  have hα1i : α (DihedralGroup.sr (1 - (i : ZMod n))) = DihedralGroup.sr (i : ZMod n) := by
    simp [α]
  have hβ0 : β (DihedralGroup.sr 0) = DihedralGroup.sr (1 - (i : ZMod n)) := by simp [β]
  have hβ1 : β (DihedralGroup.sr 1) = DihedralGroup.sr (i : ZMod n) := by
    simp [β, hu_val]; ring
  have hβi : β (DihedralGroup.sr (i : ZMod n)) = DihedralGroup.sr 1 := by
    simp only [β, dihedralAffAut_sr, hu_val, DihedralGroup.sr.injEq]
    linear_combination h2i_zmod
  have hβ1i : β (DihedralGroup.sr (1 - (i : ZMod n))) = DihedralGroup.sr 0 := by
    simp only [β, dihedralAffAut_sr, hu_val, DihedralGroup.sr.injEq]
    linear_combination -h2i_zmod
  have hα_mem : α ∈ autSetStab (DihedralGroup n) (dihedralTalebiASet n i) := by
    rw [mem_autSetStab_iff]; ext x
    simp only [Set.mem_image, mem_dihedralTalebiASet_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩
      · exact Or.inr (Or.inl hα0)
      · exact Or.inl hα1
      · exact Or.inr (Or.inr (Or.inr hαi))
      · exact Or.inr (Or.inr (Or.inl hα1i))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨DihedralGroup.sr 1, Or.inr (Or.inl rfl), hα1⟩
      · exact ⟨DihedralGroup.sr 0, Or.inl rfl, hα0⟩
      · exact ⟨DihedralGroup.sr (1 - (i : ZMod n)), Or.inr (Or.inr (Or.inr rfl)), hα1i⟩
      · exact ⟨DihedralGroup.sr (i : ZMod n), Or.inr (Or.inr (Or.inl rfl)), hαi⟩
  have hβ_mem : β ∈ autSetStab (DihedralGroup n) (dihedralTalebiASet n i) := by
    rw [mem_autSetStab_iff]; ext x
    simp only [Set.mem_image, mem_dihedralTalebiASet_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inr hβ0))
      · exact Or.inr (Or.inr (Or.inl hβ1))
      · exact Or.inr (Or.inl hβi)
      · exact Or.inl hβ1i
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨DihedralGroup.sr (1 - (i : ZMod n)), Or.inr (Or.inr (Or.inr rfl)), hβ1i⟩
      · exact ⟨DihedralGroup.sr (i : ZMod n), Or.inr (Or.inr (Or.inl rfl)), hβi⟩
      · exact ⟨DihedralGroup.sr 1, Or.inr (Or.inl rfl), hβ1⟩
      · exact ⟨DihedralGroup.sr 0, Or.inl rfl, hβ0⟩
  have hfrom0 : ∀ c ∈ dihedralTalebiASet n i,
      ∃ σ ∈ autSetStab (DihedralGroup n) (dihedralTalebiASet n i), σ (DihedralGroup.sr 0) = c := by
    rintro c (rfl | rfl | rfl | rfl)
    · exact ⟨1, (autSetStab _ _).one_mem, rfl⟩
    · exact ⟨α, hα_mem, hα0⟩
    · exact ⟨β * α, (autSetStab _ _).mul_mem hβ_mem hα_mem, by rw [MulAut.mul_apply, hα0, hβ1]⟩
    · exact ⟨β, hβ_mem, hβ0⟩
  refine ⟨⟨hinv, hgen⟩, Or.inl fun c hc c' hc' ↦ ?_⟩
  obtain ⟨σ₁, hσ₁, rfl⟩ := hfrom0 c hc
  obtain ⟨σ₂, hσ₂, rfl⟩ := hfrom0 c' hc'
  exact ⟨σ₂ * σ₁⁻¹, (autSetStab _ _).mul_mem hσ₂ ((autSetStab _ _).inv_mem hσ₁), by simp⟩

/-- Every set in the second Talebi family has cardinality $4$. -/
theorem natCard_dihedralTalebiBSet {n k : ℕ} (h : IsTalebiFamilyBWitness n k) :
    Nat.card ↥(dihedralTalebiBSet n k) = 4 := by
  rcases h with ⟨hn, hk1, hkn2, hcop, hmod⟩
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  have h1_ne_0 : (1 : ZMod n) ≠ 0 := one_ne_zero
  have hk1_ne_0 : ((k + 1 : ℕ) : ZMod n) ≠ 0 :=
    zmod_natCast_ne_zero_of_bounds (by omega) (by omega)
  have hk1_ne_1 : ((k + 1 : ℕ) : ZMod n) ≠ 1 :=
    zmod_natCast_ne_one_of_bounds (by omega) (by omega)
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime k hcop
  have hu_val : (u : ZMod n) = (k : ZMod n) := rfl
  have hpoly : 1 + (k : ZMod n) + (k : ZMod n) ^ 2 + (k : ZMod n) ^ 3 = 0 := by
    have h0 : ((1 + k + k ^ 2 + k ^ 3 : ℕ) : ZMod n) = 0 :=
      (ZMod.natCast_eq_zero_iff _ n).mpr (Nat.modEq_zero_iff_dvd.mp hmod)
    simpa [Nat.cast_add, Nat.cast_pow] using h0
  have hk2_ne_0 : ((k ^ 2 + k + 1 : ℕ) : ZMod n) ≠ 0 := by
    intro h0
    have h0' : (k : ZMod n) ^ 2 + (k : ZMod n) + 1 = 0 := by
      simpa [Nat.cast_add, Nat.cast_pow] using h0
    have hk3 : (u : ZMod n) ^ 3 = 0 := by
      rw [hu_val]; linear_combination hpoly - h0'
    exact Units.ne_zero (u ^ 3) (by simpa using hk3)
  have hk2_ne_1 : ((k ^ 2 + k + 1 : ℕ) : ZMod n) ≠ 1 := by
    intro h1
    have h1' : (k : ZMod n) ^ 2 + (k : ZMod n) = 0 := by
      have : (k : ZMod n) ^ 2 + (k : ZMod n) + 1 = 1 := by
        simpa [Nat.cast_add, Nat.cast_pow] using h1
      linear_combination this
    have hk_p1 : (k : ZMod n) + 1 = 0 := by
      have hmul : (u : ZMod n) * ((k : ZMod n) + 1) = 0 := by rw [hu_val]; linear_combination h1'
      have := congrArg (((u⁻¹ : (ZMod n)ˣ) : ZMod n) * ·) hmul
      simpa [← mul_assoc] using this
    exact hk1_ne_0 (by simpa [Nat.cast_add] using hk_p1)
  have hk2_ne_k1 : ((k + 1 : ℕ) : ZMod n) ≠ ((k ^ 2 + k + 1 : ℕ) : ZMod n) := by
    intro heq
    have hk_sq : (u : ZMod n) ^ 2 = 0 := by
      have heq' : (k : ZMod n) + 1 = (k : ZMod n) ^ 2 + (k : ZMod n) + 1 := by
        simpa [Nat.cast_add, Nat.cast_pow] using heq
      rw [hu_val]; linear_combination -heq'
    exact Units.ne_zero (u ^ 2) (by simpa using hk_sq)
  exact natCard_four_set
    (fun h ↦ h1_ne_0 (DihedralGroup.sr.inj h).symm)
    (fun h ↦ hk1_ne_0 (DihedralGroup.sr.inj h).symm)
    (fun h ↦ hk2_ne_0 (DihedralGroup.sr.inj h).symm)
    (fun h ↦ hk1_ne_1 (DihedralGroup.sr.inj h).symm)
    (fun h ↦ hk2_ne_1 (DihedralGroup.sr.inj h).symm)
    (fun h ↦ hk2_ne_k1 (DihedralGroup.sr.inj h))

/-- Every set in the second Talebi family is a transitive inverse-closed generating set of
`DihedralGroup n`. -/
theorem isTransitiveGenSet_dihedralTalebiBSet {n k : ℕ} (h : IsTalebiFamilyBWitness n k) :
    IsTransitiveGenSet (dihedralTalebiBSet n k) := by
  rcases h with ⟨hn, hk1, hkn2, hcop, hmod⟩
  have hsub_C2 : dihedralGenSetC2 n ⊆ dihedralTalebiBSet n k := by
    intro x hx; rcases mem_dihedralGenSetC2_iff.mp hx with rfl | rfl <;> simp
  have hgen : Subgroup.closure (dihedralTalebiBSet n k) = ⊤ :=
    top_le_iff.mp ((isInvClosedGenSet_dihedralGenSetC2 n).closure_eq_top ▸
      Subgroup.closure_mono hsub_C2)
  have hinv : IsInvClosedSet (dihedralTalebiBSet n k) :=
    isInvClosedSet_of_subset_reflections ⟨DihedralGroup.sr 0, by simp⟩
      (by rintro _ (rfl | rfl | rfl | rfl) <;> exact sr_mem_dihedralAllReflections _)
  have hpoly : 1 + (k : ZMod n) + (k : ZMod n) ^ 2 + (k : ZMod n) ^ 3 = 0 := by
    have h0 : ((1 + k + k ^ 2 + k ^ 3 : ℕ) : ZMod n) = 0 :=
      (ZMod.natCast_eq_zero_iff _ n).mpr (Nat.modEq_zero_iff_dvd.mp hmod)
    simpa [Nat.cast_add, Nat.cast_pow] using h0
  let γ : MulAut (DihedralGroup n) := dihedralAffAut n (ZMod.unitOfCoprime k hcop) 1
  have hγ0 : γ (DihedralGroup.sr 0) = DihedralGroup.sr 1 := by simp [γ]
  have hγ1 : γ (DihedralGroup.sr 1) = DihedralGroup.sr ((k + 1 : ℕ) : ZMod n) := by
    simp [γ, Nat.cast_add]
  have hγ2 : γ (DihedralGroup.sr ((k + 1 : ℕ) : ZMod n)) =
      DihedralGroup.sr ((k ^ 2 + k + 1 : ℕ) : ZMod n) := by
    simp only [γ, dihedralAffAut_sr, ZMod.coe_unitOfCoprime, DihedralGroup.sr.injEq,
      Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    ring
  have hγ3 : γ (DihedralGroup.sr ((k ^ 2 + k + 1 : ℕ) : ZMod n)) = DihedralGroup.sr 0 := by
    simp only [γ, dihedralAffAut_sr, ZMod.coe_unitOfCoprime, DihedralGroup.sr.injEq,
      Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    linear_combination hpoly
  have hγ_mem : γ ∈ autSetStab (DihedralGroup n) (dihedralTalebiBSet n k) := by
    rw [mem_autSetStab_iff]; ext x
    simp only [Set.mem_image, mem_dihedralTalebiBSet_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩
      · exact Or.inr (Or.inl hγ0)
      · exact Or.inr (Or.inr (Or.inl hγ1))
      · exact Or.inr (Or.inr (Or.inr hγ2))
      · exact Or.inl hγ3
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨DihedralGroup.sr ((k ^ 2 + k + 1 : ℕ) : ZMod n), Or.inr (Or.inr (Or.inr rfl)), hγ3⟩
      · exact ⟨DihedralGroup.sr 0, Or.inl rfl, hγ0⟩
      · exact ⟨DihedralGroup.sr 1, Or.inr (Or.inl rfl), hγ1⟩
      · exact ⟨DihedralGroup.sr ((k + 1 : ℕ) : ZMod n), Or.inr (Or.inr (Or.inl rfl)), hγ2⟩
  have hfrom0 : ∀ c ∈ dihedralTalebiBSet n k,
      ∃ σ ∈ autSetStab (DihedralGroup n) (dihedralTalebiBSet n k), σ (DihedralGroup.sr 0) = c := by
    rintro c (rfl | rfl | rfl | rfl)
    · exact ⟨1, (autSetStab _ _).one_mem, rfl⟩
    · exact ⟨γ, hγ_mem, hγ0⟩
    · exact ⟨γ * γ, (autSetStab _ _).mul_mem hγ_mem hγ_mem, by rw [MulAut.mul_apply, hγ0, hγ1]⟩
    · exact ⟨γ * (γ * γ), (autSetStab _ _).mul_mem hγ_mem ((autSetStab _ _).mul_mem hγ_mem hγ_mem),
        by rw [MulAut.mul_apply, MulAut.mul_apply, hγ0, hγ1, hγ2]⟩
  refine ⟨⟨hinv, hgen⟩, Or.inl fun c hc c' hc' ↦ ?_⟩
  obtain ⟨σ₁, hσ₁, rfl⟩ := hfrom0 c hc
  obtain ⟨σ₂, hσ₂, rfl⟩ := hfrom0 c' hc'
  exact ⟨σ₂ * σ₁⁻¹, (autSetStab _ _).mul_mem hσ₂ ((autSetStab _ _).inv_mem hσ₁), by simp⟩

/-! ### 3. The New Klein-Four Family (`ex:new`) and Congruence Consequences (`rem:talebi`) -/

/-- Parameter and congruence conditions for the new four-valent Klein-four family on $D_{2n}$:
$n \ge 5$, pairwise coprime $1 < i, j, k < n$ each sharing a nontrivial divisor with $n$, and
involutions $\ell, m$ modulo $n$ ($\ell, m, \ell m \not\equiv 1 \pmod n$) satisfying
$k \equiv j\ell + i \equiv im + j \pmod n$ and $i(\ell + 1) \equiv j(m + 1) \equiv 0 \pmod n$. -/
def IsNewFamilyWitness (n i j k ℓ m : ℕ) : Prop :=
  5 ≤ n ∧
    (1 < i ∧ i < n ∧ 1 < j ∧ j < n ∧ 1 < k ∧ k < n) ∧
    (Nat.Coprime i j ∧ Nat.Coprime i k ∧ Nat.Coprime j k) ∧
    (1 < Nat.gcd i n ∧ 1 < Nat.gcd j n ∧ 1 < Nat.gcd k n) ∧
    (ℓ ^ 2 ≡ 1 [MOD n] ∧ m ^ 2 ≡ 1 [MOD n]) ∧
    (¬ (ℓ ≡ 1 [MOD n]) ∧ ¬ (m ≡ 1 [MOD n]) ∧ ¬ (ℓ * m ≡ 1 [MOD n])) ∧
    (k ≡ j * ℓ + i [MOD n] ∧ k ≡ i * m + j [MOD n]) ∧
    (i * (ℓ + 1) ≡ 0 [MOD n] ∧ j * (m + 1) ≡ 0 [MOD n])

theorem isNewFamilyWitness_def (n i j k ℓ m : ℕ) :
    IsNewFamilyWitness n i j k ℓ m =
      (5 ≤ n ∧
        (1 < i ∧ i < n ∧ 1 < j ∧ j < n ∧ 1 < k ∧ k < n) ∧
        (Nat.Coprime i j ∧ Nat.Coprime i k ∧ Nat.Coprime j k) ∧
        (1 < Nat.gcd i n ∧ 1 < Nat.gcd j n ∧ 1 < Nat.gcd k n) ∧
        (ℓ ^ 2 ≡ 1 [MOD n] ∧ m ^ 2 ≡ 1 [MOD n]) ∧
        (¬ (ℓ ≡ 1 [MOD n]) ∧ ¬ (m ≡ 1 [MOD n]) ∧ ¬ (ℓ * m ≡ 1 [MOD n])) ∧
        (k ≡ j * ℓ + i [MOD n] ∧ k ≡ i * m + j [MOD n]) ∧
        (i * (ℓ + 1) ≡ 0 [MOD n] ∧ j * (m + 1) ≡ 0 [MOD n])) := rfl

@[simp, grind =] theorem isNewFamilyWitness_iff {n i j k ℓ m : ℕ} :
    IsNewFamilyWitness n i j k ℓ m ↔
      5 ≤ n ∧
        (1 < i ∧ i < n ∧ 1 < j ∧ j < n ∧ 1 < k ∧ k < n) ∧
        (Nat.Coprime i j ∧ Nat.Coprime i k ∧ Nat.Coprime j k) ∧
        (1 < Nat.gcd i n ∧ 1 < Nat.gcd j n ∧ 1 < Nat.gcd k n) ∧
        (ℓ ^ 2 ≡ 1 [MOD n] ∧ m ^ 2 ≡ 1 [MOD n]) ∧
        (¬ (ℓ ≡ 1 [MOD n]) ∧ ¬ (m ≡ 1 [MOD n]) ∧ ¬ (ℓ * m ≡ 1 [MOD n])) ∧
        (k ≡ j * ℓ + i [MOD n] ∧ k ≡ i * m + j [MOD n]) ∧
        (i * (ℓ + 1) ≡ 0 [MOD n] ∧ j * (m + 1) ≡ 0 [MOD n]) := Iff.rfl

/-- The four-element reflection set $\{b, ba^i, ba^j, ba^k\} \subseteq D_{2n}$. -/
def dihedralNewSet (n i j k : ℕ) : Set (DihedralGroup n) :=
  {DihedralGroup.sr 0, DihedralGroup.sr (i : ZMod n), DihedralGroup.sr (j : ZMod n),
    DihedralGroup.sr (k : ZMod n)}

theorem dihedralNewSet_def (n i j k : ℕ) :
    dihedralNewSet n i j k =
      {DihedralGroup.sr 0, DihedralGroup.sr (i : ZMod n), DihedralGroup.sr (j : ZMod n),
        DihedralGroup.sr (k : ZMod n)} := rfl

@[simp, grind =] theorem mem_dihedralNewSet_iff {n i j k : ℕ} {x : DihedralGroup n} :
    x ∈ dihedralNewSet n i j k ↔
      x = DihedralGroup.sr 0 ∨ x = DihedralGroup.sr (i : ZMod n) ∨
        x = DihedralGroup.sr (j : ZMod n) ∨ x = DihedralGroup.sr (k : ZMod n) := by
  simp [dihedralNewSet]

/-- Predicate asserting that $C \subseteq D_{2n}$ arises in the new Klein-four family. -/
def IsNewFamilySet (n : ℕ) (C : Set (DihedralGroup n)) : Prop :=
  ∃ i j k ℓ m : ℕ, IsNewFamilyWitness n i j k ℓ m ∧ C = dihedralNewSet n i j k

theorem isNewFamilySet_def (n : ℕ) (C : Set (DihedralGroup n)) :
    IsNewFamilySet n C =
      (∃ i j k ℓ m : ℕ, IsNewFamilyWitness n i j k ℓ m ∧ C = dihedralNewSet n i j k) := rfl

@[simp, grind =] theorem isNewFamilySet_iff {n : ℕ} {C : Set (DihedralGroup n)} :
    IsNewFamilySet n C ↔
      ∃ i j k ℓ m : ℕ, IsNewFamilyWitness n i j k ℓ m ∧ C = dihedralNewSet n i j k := Iff.rfl

private lemma coprime_of_sq_modEq_one {a n : ℕ} (h : a ^ 2 ≡ 1 [MOD n]) : Nat.Coprime a n := by
  refine Nat.coprime_of_dvd fun p hp hpa hpn ↦ ?_
  have hmod : (a ^ 2) % p = 1 % p := h.of_dvd hpn
  have hdvd : p ∣ a ^ 2 := dvd_trans hpa (by rw [sq]; exact dvd_mul_right a a)
  rw [Nat.mod_eq_zero_of_dvd hdvd] at hmod
  exact hp.not_dvd_one (Nat.dvd_of_mod_eq_zero hmod.symm)

/-- Under `IsNewFamilyWitness`, $\gcd(\ell, n) = 1$. -/
theorem IsNewFamilyWitness.coprime_left {n i j k ℓ m : ℕ} (h : IsNewFamilyWitness n i j k ℓ m) :
    Nat.Coprime ℓ n := coprime_of_sq_modEq_one h.2.2.2.2.1.1

/-- Under `IsNewFamilyWitness`, $\gcd(m, n) = 1$. -/
theorem IsNewFamilyWitness.coprime_right {n i j k ℓ m : ℕ} (h : IsNewFamilyWitness n i j k ℓ m) :
    Nat.Coprime m n := coprime_of_sq_modEq_one h.2.2.2.2.1.2

/-- Under `IsNewFamilyWitness`, $j \equiv k\ell + i \pmod{n}$. -/
theorem IsNewFamilyWitness.modEq_j {n i j k ℓ m : ℕ} (h : IsNewFamilyWitness n i j k ℓ m) :
    j ≡ k * ℓ + i [MOD n] := by
  have hkℓ := (h.2.2.2.2.2.2.1.1.mul_right ℓ).add_right i
  have hstep : (j * ℓ + i) * ℓ + i = j * ℓ ^ 2 + i * (ℓ + 1) := by ring
  rw [hstep] at hkℓ
  have hrhs : j * ℓ ^ 2 + i * (ℓ + 1) ≡ j * 1 + 0 [MOD n] :=
    (h.2.2.2.2.1.1.mul_left j).add h.2.2.2.2.2.2.2.1
  simpa using (hkℓ.trans hrhs).symm

/-- Under `IsNewFamilyWitness`, $i \equiv km + j \pmod{n}$. -/
theorem IsNewFamilyWitness.modEq_i {n i j k ℓ m : ℕ} (h : IsNewFamilyWitness n i j k ℓ m) :
    i ≡ k * m + j [MOD n] := by
  have hkm := (h.2.2.2.2.2.2.1.2.mul_right m).add_right j
  have hstep : (i * m + j) * m + j = i * m ^ 2 + j * (m + 1) := by ring
  rw [hstep] at hkm
  have hrhs : i * m ^ 2 + j * (m + 1) ≡ i * 1 + 0 [MOD n] :=
    (h.2.2.2.2.1.2.mul_left i).add h.2.2.2.2.2.2.2.2
  simpa using (hkm.trans hrhs).symm

/-- Under `IsNewFamilyWitness`, $k(\ell m + 1) \equiv 0 \pmod{n}$. -/
theorem IsNewFamilyWitness.ann_k {n i j k ℓ m : ℕ} (h : IsNewFamilyWitness n i j k ℓ m) :
    k * (ℓ * m + 1) ≡ 0 [MOD n] := by
  have hmod_z : ((k * (ℓ * m + 1) : ℕ) : ZMod n) = 0 := by
    have hk1 : (k : ZMod n) = (j : ZMod n) * (ℓ : ZMod n) + (i : ZMod n) := by
      have := (ZMod.natCast_eq_natCast_iff k (j * ℓ + i) n).mpr h.2.2.2.2.2.2.1.1
      simpa [Nat.cast_add, Nat.cast_mul] using this
    have hk2 : (k : ZMod n) = (i : ZMod n) * (m : ZMod n) + (j : ZMod n) := by
      have := (ZMod.natCast_eq_natCast_iff k (i * m + j) n).mpr h.2.2.2.2.2.2.1.2
      simpa [Nat.cast_add, Nat.cast_mul] using this
    have hk12 : (j : ZMod n) * (ℓ : ZMod n) + (i : ZMod n) =
        (i : ZMod n) * (m : ZMod n) + (j : ZMod n) := hk1.symm.trans hk2
    have hi_ann : (i : ZMod n) * ((ℓ : ZMod n) + 1) = 0 := by
      have := (ZMod.natCast_eq_zero_iff (i * (ℓ + 1)) n).mpr
        (Nat.modEq_zero_iff_dvd.mp h.2.2.2.2.2.2.2.1)
      simpa [Nat.cast_mul, Nat.cast_add] using this
    have hj_ann : (j : ZMod n) * ((m : ZMod n) + 1) = 0 := by
      have := (ZMod.natCast_eq_zero_iff (j * (m + 1)) n).mpr
        (Nat.modEq_zero_iff_dvd.mp h.2.2.2.2.2.2.2.2)
      simpa [Nat.cast_mul, Nat.cast_add] using this
    push_cast
    rw [hk2]
    linear_combination (m : ZMod n) ^ 2 * hi_ann + hj_ann + (m : ZMod n) * hk12
  exact Nat.modEq_zero_iff_dvd.mpr ((ZMod.natCast_eq_zero_iff _ n).mp hmod_z)

private lemma int_gcd_eq_of_zmod_mul_unit {n x : ℕ} [NeZero n] {d : ℤ} {u : (ZMod n)ˣ}
    (heq : (d : ZMod n) = (x : ZMod n) * (u : ZMod n)) :
    Int.gcd d n = Nat.gcd x n := by
  have hdvd1 : (n : ℤ) ∣ d - (x : ℤ) * (u : ZMod n).val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; rw [ZMod.natCast_zmod_val, heq, sub_self]
  have hcop_u : Nat.Coprime (u : ZMod n).val n := ZMod.val_coe_unit_coprime u
  apply Nat.dvd_antisymm
  · have hdn_nat : Int.gcd d n ∣ n := Int.ofNat_dvd.mp (Int.gcd_dvd_right d n)
    refine Nat.dvd_gcd ?_ hdn_nat
    have hd_d : (Int.gcd d n : ℤ) ∣ d := Int.gcd_dvd_left d n
    have hd_n : (Int.gcd d n : ℤ) ∣ (n : ℤ) := Int.gcd_dvd_right d n
    have hd_xu : Int.gcd d n ∣ x * (u : ZMod n).val := by
      have hz : (Int.gcd d n : ℤ) ∣ (x : ℤ) * (u : ZMod n).val := by
        have hsum : (x : ℤ) * (u : ZMod n).val = d - (d - (x : ℤ) * (u : ZMod n).val) := by ring
        rw [hsum]; exact dvd_sub hd_d (dvd_trans hd_n hdvd1)
      exact Int.ofNat_dvd.mp hz
    exact (hcop_u.symm.coprime_dvd_left hdn_nat).dvd_of_dvd_mul_right hd_xu
  · refine Int.dvd_gcd ?_ (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right x n))
    have hx : (Nat.gcd x n : ℤ) ∣ (x : ℤ) * (u : ZMod n).val :=
      dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left x n)) _
    have hn : (Nat.gcd x n : ℤ) ∣ d - (x : ℤ) * (u : ZMod n).val :=
      dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right x n)) hdvd1
    have hsum : d = (d - (x : ℤ) * (u : ZMod n).val) + (x : ℤ) * (u : ZMod n).val := by ring
    rw [hsum]; exact dvd_add hn hx

/-- Difference gcd identity $\gcd(k - i, n) = \gcd(j, n)$ under `IsNewFamilyWitness`. -/
theorem IsNewFamilyWitness.gcd_sub_ki {n i j k ℓ m : ℕ} (h : IsNewFamilyWitness n i j k ℓ m) :
    Int.gcd ((k : ℤ) - i) n = Nat.gcd j n := by
  have : NeZero n := ⟨by have := h.1; omega⟩
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime ℓ h.coprime_left
  refine int_gcd_eq_of_zmod_mul_unit (u := u) ?_
  have hk1 := (ZMod.natCast_eq_natCast_iff k (j * ℓ + i) n).mpr h.2.2.2.2.2.2.1.1
  push_cast at hk1 ⊢
  change (k : ZMod n) - (i : ZMod n) = (j : ZMod n) * (ℓ : ZMod n)
  linear_combination hk1

/-- Difference gcd identity $\gcd(j - k, n) = \gcd(i, n)$ under `IsNewFamilyWitness`. -/
theorem IsNewFamilyWitness.gcd_sub_jk {n i j k ℓ m : ℕ} (h : IsNewFamilyWitness n i j k ℓ m) :
    Int.gcd ((j : ℤ) - k) n = Nat.gcd i n := by
  have : NeZero n := ⟨by have := h.1; omega⟩
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime m h.coprime_right
  refine int_gcd_eq_of_zmod_mul_unit (u := -u) ?_
  have hk2 := (ZMod.natCast_eq_natCast_iff k (i * m + j) n).mpr h.2.2.2.2.2.2.1.2
  push_cast at hk2 ⊢
  change (j : ZMod n) - (k : ZMod n) = (i : ZMod n) * (-(m : ZMod n))
  linear_combination -hk2

/-- Difference gcd identity $\gcd(i - j, n) = \gcd(k, n)$ under `IsNewFamilyWitness`. -/
theorem IsNewFamilyWitness.gcd_sub_ij {n i j k ℓ m : ℕ} (h : IsNewFamilyWitness n i j k ℓ m) :
    Int.gcd ((i : ℤ) - j) n = Nat.gcd k n := by
  have : NeZero n := ⟨by have := h.1; omega⟩
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime ℓ h.coprime_left
  refine int_gcd_eq_of_zmod_mul_unit (u := -u) ?_
  have hj1 := (ZMod.natCast_eq_natCast_iff j (k * ℓ + i) n).mpr h.modEq_j
  push_cast at hj1 ⊢
  change (i : ZMod n) - (j : ZMod n) = (k : ZMod n) * (-(ℓ : ZMod n))
  linear_combination -hj1

/-- Every set in the new Klein-four family has cardinality $4$. -/
theorem natCard_dihedralNewSet {n i j k ℓ m : ℕ} (h : IsNewFamilyWitness n i j k ℓ m) :
    Nat.card ↥(dihedralNewSet n i j k) = 4 := by
  rcases h with ⟨hn, ⟨hi1, hin, hj1, hjn, hk1, hkn⟩, ⟨hij, hik, hjk⟩, _⟩
  have : NeZero n := ⟨by omega⟩
  have hi0 := zmod_natCast_ne_zero_of_bounds (by omega) hin
  have hj0 := zmod_natCast_ne_zero_of_bounds (by omega) hjn
  have hk0 := zmod_natCast_ne_zero_of_bounds (by omega) hkn
  have hne_zmod : ∀ {a b : ℕ}, 1 < a → a < n → b < n → Nat.Coprime a b →
      (a : ZMod n) ≠ (b : ZMod n) := fun {a b} ha1 han hbn hcop heq ↦ by
    have hab : a = b := by
      have hv := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt han, ZMod.val_natCast_of_lt hbn] at hv
    subst hab
    have := hcop.gcd_eq_one; rw [Nat.gcd_self] at this; omega
  exact natCard_four_set
    (fun h ↦ hi0 (DihedralGroup.sr.inj h).symm)
    (fun h ↦ hj0 (DihedralGroup.sr.inj h).symm)
    (fun h ↦ hk0 (DihedralGroup.sr.inj h).symm)
    (fun h ↦ hne_zmod hi1 hin hjn hij (DihedralGroup.sr.inj h))
    (fun h ↦ hne_zmod hi1 hin hkn hik (DihedralGroup.sr.inj h))
    (fun h ↦ hne_zmod hj1 hjn hkn hjk (DihedralGroup.sr.inj h))

/-- Every set in the new Klein-four family is a transitive inverse-closed generating set of
`DihedralGroup n`. -/
theorem isTransitiveGenSet_dihedralNewSet {n i j k ℓ m : ℕ} (h : IsNewFamilyWitness n i j k ℓ m) :
    IsTransitiveGenSet (dihedralNewSet n i j k) := by
  have hinv : IsInvClosedSet (dihedralNewSet n i j k) :=
    isInvClosedSet_of_subset_reflections ⟨DihedralGroup.sr 0, by simp⟩
      (by rintro _ (rfl | rfl | rfl | rfl) <;> exact sr_mem_dihedralAllReflections _)
  have hgen : Subgroup.closure (dihedralNewSet n i j k) = ⊤ := by
    set H := Subgroup.closure (dihedralNewSet n i j k)
    have hsr0 : DihedralGroup.sr 0 ∈ H := Subgroup.subset_closure (by simp)
    have hsri : DihedralGroup.sr (i : ZMod n) ∈ H := Subgroup.subset_closure (by simp)
    have hsrj : DihedralGroup.sr (j : ZMod n) ∈ H := Subgroup.subset_closure (by simp)
    have hri : DihedralGroup.r (i : ZMod n) ∈ H := by
      simpa using H.mul_mem hsr0 hsri
    have hrj : DihedralGroup.r (j : ZMod n) ∈ H := by
      simpa using H.mul_mem hsr0 hsrj
    have hr1 : DihedralGroup.r 1 ∈ H := by
      have hbez := Nat.gcd_eq_gcd_ab i j
      rw [h.2.2.1.1.gcd_eq_one, Nat.cast_one] at hbez
      have hprod := H.mul_mem (H.zpow_mem hri (Nat.gcdA i j)) (H.zpow_mem hrj (Nat.gcdB i j))
      rw [DihedralGroup.r_zpow, DihedralGroup.r_zpow, DihedralGroup.r_mul_r] at hprod
      have hz : (i : ZMod n) * (Nat.gcdA i j : ZMod n) +
          (j : ZMod n) * (Nat.gcdB i j : ZMod n) = 1 := by
        simpa [Int.cast_add, Int.cast_mul] using congrArg (Int.cast : ℤ → ZMod n) hbez.symm
      rwa [hz] at hprod
    rw [eq_top_iff]; rintro (z | z) _
    · rcases eq_or_ne n 0 with rfl | hn0
      · exact absurd h.1 (by omega)
      · have : NeZero n := ⟨hn0⟩
        have hz_pow : DihedralGroup.r 1 ^ z.val = DihedralGroup.r z := by
          rw [DihedralGroup.r_pow, one_mul, ZMod.natCast_zmod_val]
        exact hz_pow ▸ H.pow_mem hr1 z.val
    · rcases eq_or_ne n 0 with rfl | hn0
      · exact absurd h.1 (by omega)
      · have : NeZero n := ⟨hn0⟩
        have hz_pow : DihedralGroup.sr 0 * DihedralGroup.r 1 ^ z.val = DihedralGroup.sr z := by
          rw [DihedralGroup.r_pow, one_mul, ZMod.natCast_zmod_val, DihedralGroup.sr_mul_r, zero_add]
        exact hz_pow ▸ H.mul_mem hsr0 (H.pow_mem hr1 z.val)
  let σ₁ : MulAut (DihedralGroup n) :=
    dihedralAffAut n (ZMod.unitOfCoprime ℓ h.coprime_left) (i : ZMod n)
  let σ₂ : MulAut (DihedralGroup n) :=
    dihedralAffAut n (ZMod.unitOfCoprime m h.coprime_right) (j : ZMod n)
  have hσ₁_0 : σ₁ (DihedralGroup.sr 0) = DihedralGroup.sr (i : ZMod n) := by simp [σ₁]
  have hσ₁_i : σ₁ (DihedralGroup.sr (i : ZMod n)) = DihedralGroup.sr 0 := by
    simp only [σ₁, dihedralAffAut_sr, ZMod.coe_unitOfCoprime, DihedralGroup.sr.injEq]
    have h0 := (ZMod.natCast_eq_zero_iff (i * (ℓ + 1)) n).mpr
      (Nat.modEq_zero_iff_dvd.mp h.2.2.2.2.2.2.2.1)
    push_cast at h0; linear_combination h0
  have hσ₁_j : σ₁ (DihedralGroup.sr (j : ZMod n)) = DihedralGroup.sr (k : ZMod n) := by
    simp only [σ₁, dihedralAffAut_sr, ZMod.coe_unitOfCoprime, DihedralGroup.sr.injEq]
    have hk := (ZMod.natCast_eq_natCast_iff k (j * ℓ + i) n).mpr h.2.2.2.2.2.2.1.1
    push_cast at hk; linear_combination -hk
  have hσ₁_k : σ₁ (DihedralGroup.sr (k : ZMod n)) = DihedralGroup.sr (j : ZMod n) := by
    simp only [σ₁, dihedralAffAut_sr, ZMod.coe_unitOfCoprime, DihedralGroup.sr.injEq]
    have hj := (ZMod.natCast_eq_natCast_iff j (k * ℓ + i) n).mpr h.modEq_j
    push_cast at hj; linear_combination -hj
  have hσ₂_0 : σ₂ (DihedralGroup.sr 0) = DihedralGroup.sr (j : ZMod n) := by simp [σ₂]
  have hσ₂_j : σ₂ (DihedralGroup.sr (j : ZMod n)) = DihedralGroup.sr 0 := by
    simp only [σ₂, dihedralAffAut_sr, ZMod.coe_unitOfCoprime, DihedralGroup.sr.injEq]
    have h0 := (ZMod.natCast_eq_zero_iff (j * (m + 1)) n).mpr
      (Nat.modEq_zero_iff_dvd.mp h.2.2.2.2.2.2.2.2)
    push_cast at h0; linear_combination h0
  have hσ₂_i : σ₂ (DihedralGroup.sr (i : ZMod n)) = DihedralGroup.sr (k : ZMod n) := by
    simp only [σ₂, dihedralAffAut_sr, ZMod.coe_unitOfCoprime, DihedralGroup.sr.injEq]
    have hk := (ZMod.natCast_eq_natCast_iff k (i * m + j) n).mpr h.2.2.2.2.2.2.1.2
    push_cast at hk; linear_combination -hk
  have hσ₂_k : σ₂ (DihedralGroup.sr (k : ZMod n)) = DihedralGroup.sr (i : ZMod n) := by
    simp only [σ₂, dihedralAffAut_sr, ZMod.coe_unitOfCoprime, DihedralGroup.sr.injEq]
    have hi := (ZMod.natCast_eq_natCast_iff i (k * m + j) n).mpr h.modEq_i
    push_cast at hi; linear_combination -hi
  have hσ₁_mem : σ₁ ∈ autSetStab (DihedralGroup n) (dihedralNewSet n i j k) := by
    rw [mem_autSetStab_iff]; ext x
    simp only [Set.mem_image, mem_dihedralNewSet_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩
      · exact Or.inr (Or.inl hσ₁_0)
      · exact Or.inl hσ₁_i
      · exact Or.inr (Or.inr (Or.inr hσ₁_j))
      · exact Or.inr (Or.inr (Or.inl hσ₁_k))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨DihedralGroup.sr (i : ZMod n), Or.inr (Or.inl rfl), hσ₁_i⟩
      · exact ⟨DihedralGroup.sr 0, Or.inl rfl, hσ₁_0⟩
      · exact ⟨DihedralGroup.sr (k : ZMod n), Or.inr (Or.inr (Or.inr rfl)), hσ₁_k⟩
      · exact ⟨DihedralGroup.sr (j : ZMod n), Or.inr (Or.inr (Or.inl rfl)), hσ₁_j⟩
  have hσ₂_mem : σ₂ ∈ autSetStab (DihedralGroup n) (dihedralNewSet n i j k) := by
    rw [mem_autSetStab_iff]; ext x
    simp only [Set.mem_image, mem_dihedralNewSet_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inl hσ₂_0))
      · exact Or.inr (Or.inr (Or.inr hσ₂_i))
      · exact Or.inl hσ₂_j
      · exact Or.inr (Or.inl hσ₂_k)
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨DihedralGroup.sr (j : ZMod n), Or.inr (Or.inr (Or.inl rfl)), hσ₂_j⟩
      · exact ⟨DihedralGroup.sr (k : ZMod n), Or.inr (Or.inr (Or.inr rfl)), hσ₂_k⟩
      · exact ⟨DihedralGroup.sr 0, Or.inl rfl, hσ₂_0⟩
      · exact ⟨DihedralGroup.sr (i : ZMod n), Or.inr (Or.inl rfl), hσ₂_i⟩
  have hfrom0 : ∀ c ∈ dihedralNewSet n i j k,
      ∃ σ ∈ autSetStab (DihedralGroup n) (dihedralNewSet n i j k), σ (DihedralGroup.sr 0) = c := by
    rintro c (rfl | rfl | rfl | rfl)
    · exact ⟨1, (autSetStab _ _).one_mem, rfl⟩
    · exact ⟨σ₁, hσ₁_mem, hσ₁_0⟩
    · exact ⟨σ₂, hσ₂_mem, hσ₂_0⟩
    · exact ⟨σ₂ * σ₁, (autSetStab _ _).mul_mem hσ₂_mem hσ₁_mem,
        by rw [MulAut.mul_apply, hσ₁_0, hσ₂_i]⟩
  refine ⟨⟨hinv, hgen⟩, Or.inl fun c hc c' hc' ↦ ?_⟩
  obtain ⟨α₁, hα₁, rfl⟩ := hfrom0 c hc
  obtain ⟨α₂, hα₂, rfl⟩ := hfrom0 c' hc'
  exact ⟨α₂ * α₁⁻¹, (autSetStab _ _).mul_mem hα₂ ((autSetStab _ _).inv_mem hα₁), by simp⟩

end Papers.arxiv_2102_10876

end
