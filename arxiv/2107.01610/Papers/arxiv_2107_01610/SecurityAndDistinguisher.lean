module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenshuo Guo, Fang-Wei Fu, "Two Public-Key
   Cryptosystems Based on Expanded Gabidulin Codes", arXiv:2107.01610 (v1),
   https://arxiv.org/abs/2107.01610. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_01610.HardProblemsAndProposals
public import TauCeti.InformationTheory.Coding.Systematic.Basic

/-!
# Security Analysis, Twisted Frobenius Distinguisher, MinRank Reductions, and Parameters

This module formalizes Sections 6 and 7 of Wenshuo Guo
and Fang-Wei Fu, *"Two Public Key Cryptosystems Based on Expanded Gabidulin Codes"*
(`arXiv:2107.01610v1`):

1. **Frobenius dimension properties and base-field invariance (Section 6.1 `\label{section5.1}`,
   `main.tex` lines 448–466)**:
   - **Proposition 5 (`\label{proposition4}`, `main.tex` line 451)**:
     `sup_codeFrobeniusPow_gabidulinCode_eq` and `finrank_sup_codeFrobeniusPow_gabidulinCode`
     proving $\dim_{\mathbb{F}_{q^m}}(\mathcal{G} + \mathcal{G}^{[1]} + \cdots +
     \mathcal{G}^{[i]}) = \min(n, k + i)$ for an $[n, k]$ Gabidulin code $\mathcal{G}$.
   - **Proposition 6 (`\label{proposition5}`, `main.tex` line 458)**:
     `finrank_sup_codeFrobeniusPow_le` ($\dim(\mathcal{C} + \mathcal{C}^{[1]} + \cdots +
     \mathcal{C}^{[i]}) \le \min(n, k(i + 1))$) and `HasGenericFrobeniusSumDim`.
   - **Base-field Frobenius invariance (`main.tex` line 465)**:
     `codeFrobeniusPow_eq_self_of_baseField` proving $\widehat{\mathcal{G}}^{[i]} =
     \widehat{\mathcal{G}}$ over $\mathbb{F}_q$.
2. **Twisted Frobenius power and distinguisher for expanded Gabidulin codes (Section 6.2,
   `main.tex` lines 467–510)**:
   - `blockEntry` and `twistedFrobeniusMatPow`: $s$-th twisted Frobenius power
     $G^{(s)} = (G_{ij}^{q^s})$ of a block matrix, and `twistedFrobeniusMatPow_phiMatMatBasis`
     proving $(\Phi_{\mathcal{B}}(M))^{(s)} = \Phi_{\mathcal{B}}(M^{[s]})$.
   - `IsBlockInformationSet`, `isBlockInformationSet_expandedCode_iff`,
     `exists_isBlockInformationSet_expandedCode`, and
     `twistedFrobenius_generatedBy_eq_expandedCode_codeFrobeniusPow`: recovering
     $\widehat{\mathcal{C}}^{(s)} = \phi_{\mathcal{B}}(\mathcal{C}^{[s]})$ from any block
     information set $I$ without knowing $\mathcal{B}$.
   - **Proposition 7 (`\label{egabidulin}` / `\label{proposition7}`, `main.tex` line 474)**:
     `finrank_sup_expandedGabidulin_twistedFrobenius` proving
     $\dim_{\mathbb{F}_q}(\widehat{\mathcal{G}} + \widehat{\mathcal{G}}^{(1)} + \cdots +
     \widehat{\mathcal{G}}^{(i)}) = \min(nm, (k + i)m)$.
   - **Proposition 8 (`\label{proposition8}`, `main.tex` line 491)** and **Heuristic
     (`main.tex` line 503)**:
     `finrank_sup_expandedCode_twistedFrobenius_eq` and `TwistedFrobeniusHeuristic`.
3. **Generic attacks: MinRank reductions and combinatorial bounds (Section 6.3
   `\label{section5.2}`, `main.tex` lines 511–537)**:
   - `sigmaBlockMap`
     ($\sigma_n : \mathbb{F}_q^{ns} \simeq_{\mathbb{F}_q} \mathcal{M}_{n, s}(\mathbb{F}_q)$),
     `proposal1_reduces_to_minRank`, `proposal2_reduces_to_minRank`, and combinatorial
     overdetermination bounds (`proposal1_comb_case1_bound`, `proposal1_comb_case2_bound`,
     `proposal2_comb_bound`).
4. **Parameters and performance (Section 7 `\label{section7}`, `main.tex` lines 538–644)**:
   - Public-key size and information-rate formulas (`proposal1PublicKeyEntries`,
     `proposal1InfoRate`, `proposal2PublicKeyEntries`, `proposal2InfoRate`) and concrete
     verification of the suggested Table 4 parameter sets.

## Main declarations

* `Papers.arxiv_2107_01610.finrank_sup_codeFrobeniusPow_gabidulinCode`,
  `Papers.arxiv_2107_01610.codeFrobeniusPow_eq_self_of_baseField`: Frobenius sum dimension of
  Gabidulin codes (Proposition 5) and base-field Frobenius invariance.
* `Papers.arxiv_2107_01610.twistedFrobeniusMatPow`,
  `Papers.arxiv_2107_01610.twistedFrobenius_generatedBy_eq_expandedCode_codeFrobeniusPow`,
  `Papers.arxiv_2107_01610.finrank_sup_expandedGabidulin_twistedFrobenius`: twisted Frobenius
  power and expanded Gabidulin code distinguisher (Propositions 7 and 8).
* `Papers.arxiv_2107_01610.proposal1_reduces_to_minRank`,
  `Papers.arxiv_2107_01610.proposal2_reduces_to_minRank`: explicit reductions of Proposals I
  and II to MinRank instances.
* `Papers.arxiv_2107_01610.proposal1PublicKeyEntries`,
  `Papers.arxiv_2107_01610.proposal1InfoRate`,
  `Papers.arxiv_2107_01610.proposal2PublicKeyEntries`,
  `Papers.arxiv_2107_01610.proposal2InfoRate`:
  public key sizes and information rates.

## Source correspondence

* `main.tex` (`arXiv:2107.01610v1`):
  * Section 6.1 (`\label{section5.1}`, lines 448–466): Proposition 5, Proposition 6, and
    $\widehat{\mathcal{G}}^{[i]} = \widehat{\mathcal{G}}$.
  * Section 6.2 (lines 467–510): twisted Frobenius power $G^{(s)}$, block information sets,
    Proposition 7 (`\label{egabidulin}` / `\label{proposition7}`), Proposition 8, and the
    random-code Heuristic.
  * Section 6.3 (`\label{section5.2}`, lines 511–537): $\sigma_n$, MinRank reductions for
    Proposals I and II, and combinatorial attack parameter bounds.
  * Section 7 (`\label{section7}`, lines 538–644): public-key size and information rate
    formulas and Table 4 parameter sets.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Matrix Submodule TauCeti

namespace Papers.arxiv_2107_01610

/-! ### 1. Section 6.1: Frobenius powers of Gabidulin and base-field codes -/

section FrobeniusDimension

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]

/-- **Proposition 5, submodule identity (`\label{proposition4}`, `main.tex` line 451)**:
For an $[n, k]$ Gabidulin code $\mathcal{G} = \mathrm{Gab}_{n, k}(\bm{g})$ ($1 \le k \le n$,
$w_R(\bm{g}) = n$) and any $i \in \mathbb{N}$,
$$\mathcal{G} + \mathcal{G}^{[1]} + \cdots + \mathcal{G}^{[i]} =
\mathrm{Gab}_{n, \min(n, k + i)}(\bm{g}).$$ -/
theorem sup_codeFrobeniusPow_gabidulinCode_eq {n k : ℕ} {g : Fin n → E}
    (hg : rankWeight F g = n) (hk : 1 ≤ k) (i : ℕ) :
    ((⨆ r ∈ Finset.Iic i, codeFrobeniusPow F r (gabidulinCode F k g)) :
      LinearCode E (Fin n)) =
      gabidulinCode F (min n (k + i)) g := by
  apply le_antisymm
  · rw [iSup₂_le_iff]
    intro r hr
    rw [Finset.mem_Iic] at hr
    rw [gabidulinCode_def, ← generatedBy_matFrobeniusPow, Matrix.generatedBy_le_iff]
    intro s
    have hrow :
        (matFrobeniusPow (Fintype.card F) r (gabidulinGenMatrix (Fintype.card F) k g)).row s =
          vecFrobeniusPow (Fintype.card F) (r + (s : ℕ)) g := by
      ext j
      simp only [row_matFrobeniusPow, row_gabidulinGenMatrix, vecFrobeniusPow_vecFrobeniusPow,
        Nat.add_comm (s : ℕ) r]
    rw [hrow]
    by_cases hle : k + i ≤ n
    · have hmin : min n (k + i) = k + i := Nat.min_eq_right hle
      rw [hmin]
      have hidx : r + (s : ℕ) < k + i := by omega
      have hrow' : vecFrobeniusPow (Fintype.card F) (r + (s : ℕ)) g =
          (gabidulinGenMatrix (Fintype.card F) (k + i) g).row ⟨r + (s : ℕ), hidx⟩ := rfl
      rw [hrow', gabidulinCode_def]
      exact Matrix.row_mem_generatedBy _ _
    · have hmin : min n (k + i) = n := Nat.min_eq_left (by omega)
      rw [hmin, gabidulinCode_self_eq_top F hg]
      exact Submodule.mem_top
  · rw [gabidulinCode_def, Matrix.generatedBy_le_iff]
    intro m
    have hm_lt : (m : ℕ) < k + i := Nat.lt_of_lt_of_le m.2 (Nat.min_le_right n (k + i))
    let r : ℕ := if (m : ℕ) < k then 0 else (m : ℕ) - (k - 1)
    let s : ℕ := if (m : ℕ) < k then (m : ℕ) else k - 1
    have hr_le : r ≤ i := by
      dsimp [r]
      split_ifs <;> omega
    have hs_lt : s < k := by
      dsimp [s]
      split_ifs <;> omega
    have hrs_eq : r + s = (m : ℕ) := by
      dsimp [r, s]
      split_ifs <;> omega
    refine Submodule.mem_iSup_of_mem r (Submodule.mem_iSup_of_mem (Finset.mem_Iic.mpr hr_le) ?_)
    have hrow_s : vecFrobeniusPow (Fintype.card F) s g ∈ gabidulinCode F k g := by
      have heq : vecFrobeniusPow (Fintype.card F) s g =
          (gabidulinGenMatrix (Fintype.card F) k g).row ⟨s, hs_lt⟩ := rfl
      rw [heq, gabidulinCode_def]
      exact Matrix.row_mem_generatedBy _ _
    have hmem := vecFrobeniusPow_mem_codeFrobeniusPow F r hrow_s
    have hcomp : vecFrobeniusPow (Fintype.card F) r (vecFrobeniusPow (Fintype.card F) s g) =
        (gabidulinGenMatrix (Fintype.card F) (min n (k + i)) g).row m := by
      rw [vecFrobeniusPow_vecFrobeniusPow, Nat.add_comm s r, hrs_eq]
      rfl
    rwa [hcomp] at hmem

/-- **Proposition 5 (`\label{proposition4}`, `main.tex` line 451)**:
Let $\mathcal{G} \subseteq E^{\mathrm{Fin}\ n}$ be an $[n, k]$ Gabidulin code ($1 \le k \le n$,
$w_R(\bm{g}) = n$). For every $i \in \mathbb{N}$,
$$\dim_E(\mathcal{G} + \mathcal{G}^{[1]} + \cdots + \mathcal{G}^{[i]}) = \min(n, k + i).$$ -/
theorem finrank_sup_codeFrobeniusPow_gabidulinCode {n k : ℕ} {g : Fin n → E}
    (hg : rankWeight F g = n) (hk : 1 ≤ k) (i : ℕ) :
    Module.finrank E
      ((⨆ r ∈ Finset.Iic i, codeFrobeniusPow F r (gabidulinCode F k g)) :
        LinearCode E (Fin n)) =
      min n (k + i) := by
  rw [sup_codeFrobeniusPow_gabidulinCode_eq hg hk i,
    finrank_gabidulinCode F hg (Nat.min_le_left n (k + i))]

/-- **Proposition 6, deterministic upper bound (`\label{proposition5}`, `main.tex` line 458)**:
For any $[n, k]$ linear code $\mathcal{C} \subseteq E^{\mathrm{Fin}\ n}$ over $E / F$ and any
$i \in \mathbb{N}$,
$$\dim_E(\mathcal{C} + \mathcal{C}^{[1]} + \cdots + \mathcal{C}^{[i]}) \le
\min(n, k(i + 1)).$$ -/
theorem finrank_sup_codeFrobeniusPow_le [FiniteDimensional F E] {n : ℕ}
    (C : LinearCode E (Fin n)) (i : ℕ) :
    Module.finrank E
      ((⨆ r ∈ Finset.Iic i, codeFrobeniusPow F r C) : LinearCode E (Fin n)) ≤
      min n (Module.finrank E C * (i + 1)) := by
  refine le_min ?_ ?_
  · have hle := Submodule.finrank_le
      ((⨆ r ∈ Finset.Iic i, codeFrobeniusPow F r C) : LinearCode E (Fin n))
    simpa [Module.finrank_fintype_fun_eq_card] using hle
  · induction i with
    | zero =>
      have hiic0 : Finset.Iic (0 : ℕ) = {0} := by ext x; simp
      have h0 : ((⨆ r ∈ Finset.Iic 0, codeFrobeniusPow F r C) : LinearCode E (Fin n)) = C := by
        rw [hiic0, Finset.iSup_singleton, codeFrobeniusPow_zero]
      rw [h0]
      simp
    | succ i ih =>
      have hiic : Finset.Iic (i + 1) = insert (i + 1) (Finset.Iic i) := by
        ext x
        simp only [Finset.mem_Iic, Finset.mem_insert]
        omega
      rw [hiic, Finset.iSup_insert]
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
        (codeFrobeniusPow F (i + 1) C)
        ((⨆ r ∈ Finset.Iic i, codeFrobeniusPow F r C) : LinearCode E (Fin n))
      rw [finrank_codeFrobeniusPow] at hgrass
      have hmul : Module.finrank E C * (i + 1 + 1) =
          Module.finrank E C + Module.finrank E C * (i + 1) := by ring
      omega

/-- **Proposition 6 (`\label{proposition5}`, `main.tex` line 458)**:
Predicate asserting that an $[n, k]$ linear code $\mathcal{C} \subseteq E^{\mathrm{Fin}\ n}$
attains the generic Frobenius-sum dimension $\dim_E(\mathcal{C} + \mathcal{C}^{[1]} + \cdots +
\mathcal{C}^{[i]}) = \min(n, k(i + 1))$. -/
def HasGenericFrobeniusSumDim {n : ℕ} (i : ℕ) (C : LinearCode E (Fin n)) : Prop :=
  Module.finrank E
    ((⨆ r ∈ Finset.Iic i, codeFrobeniusPow F r C) : LinearCode E (Fin n)) =
    min n (Module.finrank E C * (i + 1))

omit [Field F] [Algebra F E] in
/-- Every $[n, k]$ linear code satisfies `HasGenericFrobeniusSumDim 0 C`. -/
theorem hasGenericFrobeniusSumDim_zero {n : ℕ} (C : LinearCode E (Fin n)) :
    HasGenericFrobeniusSumDim (F := F) 0 C := by
  have hle : Module.finrank E C ≤ n := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  have hiic0 : Finset.Iic (0 : ℕ) = {0} := by ext x; simp
  have h0 : ((⨆ r ∈ Finset.Iic 0, codeFrobeniusPow F r C) : LinearCode E (Fin n)) = C := by
    rw [hiic0, Finset.iSup_singleton, codeFrobeniusPow_zero]
  rw [HasGenericFrobeniusSumDim, h0]
  simp [Nat.min_eq_right hle]

/-- **Section 6.1 (`main.tex` line 465)**:
Over the base field $F = \mathbb{F}_q$ itself, the $q$-Frobenius map fixes every element
($a^{q^i} = a$), so $\mathcal{D}^{[i]} = \mathcal{D}$ for every linear code
$\mathcal{D} \subseteq F^\kappa$ and every $i \in \mathbb{N}$. -/
theorem codeFrobeniusPow_eq_self_of_baseField {κ : Type*} (i : ℕ) (D : LinearCode F κ) :
    codeFrobeniusPow F i D = D := by
  have hfix : ∀ x : F, frobeniusPow (Fintype.card F) i x = x := by
    induction i with
    | zero => intro x; simp
    | succ i ih =>
      intro x
      rw [← frobeniusPow_frobeniusPow, ih, frobeniusPow_def, pow_one, FiniteField.pow_card]
  have himg : vecFrobeniusPow (Fintype.card F) i '' (D : Set (κ → F)) = (D : Set (κ → F)) := by
    ext v
    simp only [Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have heq : vecFrobeniusPow (Fintype.card F) i w = w := by
        ext j
        exact hfix (w j)
      rwa [heq]
    · intro hv
      refine ⟨v, hv, ?_⟩
      ext j
      exact hfix (v j)
  rw [codeFrobeniusPow_def, himg, Submodule.span_eq]

end FrobeniusDimension

/-! ### 2. Section 6.2: Twisted Frobenius power and distinguisher for expanded Gabidulin codes -/

section TwistedFrobenius

variable {F E ι : Type*} [Field F] [Field E] [Algebra F E]

/-- The $(r, c)$-th $\iota \times \iota$ submatrix block
$G_{r, c} \in \mathcal{M}_{\iota, \iota}(F)$
of a block matrix $G \in \mathcal{M}_{\rho \times \iota, \kappa \times \iota}(F)$
(`main.tex` line 470). -/
def blockEntry {ρ κ : Type*} (G : Matrix (ρ × ι) (κ × ι) F) (r : ρ) (c : κ) :
    Matrix ι ι F :=
  Matrix.of fun i j ↦ G (r, i) (c, j)

omit [Field F] in
/-- Entry formula for `blockEntry`. -/
@[simp, grind =]
theorem blockEntry_apply {ρ κ : Type*} (G : Matrix (ρ × ι) (κ × ι) F) (r : ρ) (c : κ) (i j : ι) :
    blockEntry G r c i j = G (r, i) (c, j) := rfl

/-- The $(r, c)$-th block of $\Phi_{\mathcal{B}}(M)$ is $\Phi_{\mathcal{B}}(M_{r, c})$. -/
@[simp]
theorem blockEntry_phiMatMatBasis {ρ κ : Type*} [Fintype ι] [DecidableEq ι]
    (B : Module.Basis ι F E) (M : Matrix ρ κ E) (r : ρ) (c : κ) :
    blockEntry (phiMatMatBasis B M) r c = phiMatBasis B (M r c) := by
  ext i j
  rfl

/-- **Section 6.2 (`main.tex` line 470)**:
The $s$-th **twisted Frobenius power** $G^{(s)} = (G_{r, c}^{q^s})$ of a block matrix
$G \in \mathcal{M}_{\rho \times \iota, \kappa \times \iota}(F)$, obtained by raising each
$\iota \times \iota$ block $G_{r, c}$ to the matrix power $q^s$. -/
def twistedFrobeniusMatPow {ρ κ : Type*} [Fintype ι] [DecidableEq ι]
    (q s : ℕ) (G : Matrix (ρ × ι) (κ × ι) F) :
    Matrix (ρ × ι) (κ × ι) F :=
  Matrix.of fun p q' ↦ ((blockEntry G p.1 q'.1) ^ (q ^ s)) p.2 q'.2

/-- Block-entry formula for `twistedFrobeniusMatPow`. -/
@[simp]
theorem blockEntry_twistedFrobeniusMatPow {ρ κ : Type*} [Fintype ι] [DecidableEq ι]
    (q s : ℕ) (G : Matrix (ρ × ι) (κ × ι) F) (r : ρ) (c : κ) :
    blockEntry (twistedFrobeniusMatPow q s G) r c = (blockEntry G r c) ^ (q ^ s) := by
  ext i j
  rfl

/-- Fundamental commutation of twisted Frobenius power with $\Phi_{\mathcal{B}}$
(`main.tex` lines 470, 481):
$(\Phi_{\mathcal{B}}(M))^{(s)} = \Phi_{\mathcal{B}}(M^{[s]})$. -/
theorem twistedFrobeniusMatPow_phiMatMatBasis {ρ κ : Type*} [Fintype F] [Fintype ι]
    [DecidableEq ι] (s : ℕ) (B : Module.Basis ι F E) (M : Matrix ρ κ E) :
    twistedFrobeniusMatPow (Fintype.card F) s (phiMatMatBasis B M) =
      phiMatMatBasis B (matFrobeniusPow (Fintype.card F) s M) := by
  ext ⟨r, i⟩ ⟨c, j⟩
  change ((blockEntry (phiMatMatBasis B M) r c) ^ (Fintype.card F ^ s)) i j =
    phiMatBasis B ((M r c) ^ (Fintype.card F ^ s)) i j
  rw [blockEntry_phiMatMatBasis, ← map_pow]

/-- The block coordinate subset $I_S = S \times \iota \subseteq \kappa \times \iota$
associated to a subset $S \subseteq \kappa$ of block indices (`main.tex` line 470). -/
def blockCoordSet {κ : Type*} (S : Set κ) : Set (κ × ι) :=
  S ×ˢ (Set.univ : Set ι)

/-- **Section 6.2 (`main.tex` line 470)**:
A subset $S \subseteq \kappa$ defines a **block information set** $I_S = S \times \iota$ of
$\widehat{\mathcal{C}} \subseteq F^{\kappa \times \iota}$ if $I_S$ is an information set of
$\widehat{\mathcal{C}}$. -/
def IsBlockInformationSet {κ : Type*} (C : LinearCode F (κ × ι)) (S : Set κ) : Prop :=
  TauCeti.IsInformationSet C (blockCoordSet S)

/-- $S \subseteq \kappa$ is a block information set of $\widehat{\mathcal{C}} =
\phi_{\mathcal{B}}(\mathcal{C})$ if and only if $S$ is an information set of $\mathcal{C}$
(`main.tex` line 470). -/
theorem isBlockInformationSet_expandedCode_iff {κ : Type*} [Finite ι]
    (B : Module.Basis ι F E) (C : LinearCode E κ) (S : Set κ) :
    IsBlockInformationSet (expandedCode B C) S ↔ TauCeti.IsInformationSet C S := by
  rw [IsBlockInformationSet, TauCeti.isInformationSet_def, TauCeti.isInformationSet_def]
  constructor
  · intro hbij
    constructor
    · intro u₁ u₂ hEq
      have h1 : (⟨phiVecBasis B κ u₁.1, phiVecBasis_mem_expandedCode B u₁.2⟩ :
          expandedCode B C) =
          ⟨phiVecBasis B κ u₂.1, phiVecBasis_mem_expandedCode B u₂.2⟩ := by
        apply hbij.1
        ext ⟨⟨j, i⟩, ⟨hj, -⟩⟩
        have hji := congrFun hEq ⟨j, hj⟩
        simp [phiVecBasis_apply, hji]
      exact Subtype.ext ((phiVecBasis B κ).injective (congrArg Subtype.val h1))
    · intro y
      let yHat : (blockCoordSet (ι := ι) S) → F := fun p ↦ phiBasis B (y ⟨p.1.1, p.2.1⟩) p.1.2
      obtain ⟨⟨c, hc⟩, hc_eq⟩ := hbij.2 yHat
      obtain ⟨u, hu, rfl⟩ := (mem_expandedCode_iff B C c).mp hc
      refine ⟨⟨u, hu⟩, ?_⟩
      ext ⟨j, hj⟩
      apply (phiBasis B).injective
      ext i
      have hji := congrFun hc_eq ⟨(j, i), ⟨hj, trivial⟩⟩
      simpa [yHat, phiVecBasis_apply] using hji
  · intro hbij
    constructor
    · intro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ hEq
      obtain ⟨u₁, hu₁, rfl⟩ := (mem_expandedCode_iff B C c₁).mp hc₁
      obtain ⟨u₂, hu₂, rfl⟩ := (mem_expandedCode_iff B C c₂).mp hc₂
      have hu_eq : (⟨u₁, hu₁⟩ : C) = ⟨u₂, hu₂⟩ := by
        apply hbij.1
        ext ⟨j, hj⟩
        apply (phiBasis B).injective
        ext i
        have hji := congrFun hEq ⟨(j, i), ⟨hj, trivial⟩⟩
        simpa [phiVecBasis_apply] using hji
      exact Subtype.ext (congrArg (phiVecBasis B κ) (congrArg Subtype.val hu_eq))
    · intro yHat
      let y : S → E := fun j ↦ (phiBasis B).symm fun i ↦ yHat ⟨(j.1, i), ⟨j.2, trivial⟩⟩
      obtain ⟨⟨u, hu⟩, hu_eq⟩ := hbij.2 y
      refine ⟨⟨phiVecBasis B κ u, phiVecBasis_mem_expandedCode B hu⟩, ?_⟩
      ext ⟨⟨j, i⟩, ⟨hj, -⟩⟩
      have hji : u j = y ⟨j, hj⟩ := congrFun hu_eq ⟨j, hj⟩
      change phiBasis B (u j) i = yHat ⟨(j, i), ⟨hj, trivial⟩⟩
      rw [hji]
      exact congrFun ((phiBasis B).apply_symm_apply _) i

/-- Every expanded code $\widehat{\mathcal{C}} = \phi_{\mathcal{B}}(\mathcal{C})$ admits at
least one block information set (`main.tex` line 470). -/
theorem exists_isBlockInformationSet_expandedCode {κ : Type*} [Finite κ] [Finite ι]
    (B : Module.Basis ι F E) (C : LinearCode E κ) :
    ∃ S : Set κ, S.Finite ∧ IsBlockInformationSet (expandedCode B C) S := by
  obtain ⟨S, hfin, hS⟩ := TauCeti.exists_isInformationSet C
  exact ⟨S, hfin, (isBlockInformationSet_expandedCode_iff B C S).mpr hS⟩

/-- **Section 6.2 (`main.tex` line 470)**:
If $S \subseteq \kappa$ is a block information set of $\widehat{\mathcal{C}} =
\phi_{\mathcal{B}}(\mathcal{C})$ and $G_I \in \mathcal{M}_{S \times \iota, \kappa \times \iota}(F)$
is the block-systematic generator matrix of $\widehat{\mathcal{C}}$ (whose submatrix on the
columns $I_S = S \times \iota$ is the identity matrix $1$), then:
1. $G_I = \Phi_{\mathcal{B}}(G_S)$ where $G_S = h_S.\mathrm{generatorMatrix}$ is the systematic
   generator matrix of $\mathcal{C}$ on $S$, and
2. $\widehat{\mathcal{C}}^{(s)} = \langle G_I^{(s)} \rangle_F =
   \phi_{\mathcal{B}}(\mathcal{C}^{[s]})$ for every $s \in \mathbb{N}$ (independent of the
   choice of block information set $S$). -/
theorem twistedFrobenius_generatedBy_eq_expandedCode_codeFrobeniusPow {κ : Type*} [Fintype κ]
    [DecidableEq κ] [Fintype F] [Fintype ι] [DecidableEq ι]
    (B : Module.Basis ι F E) {C : LinearCode E κ} {S : Set κ} [DecidablePred (· ∈ S)]
    (hS : IsBlockInformationSet (expandedCode B C) S)
    {GI : Matrix (S × ι) (κ × ι) F}
    (hGI_gen : (expandedCode B C).IsGeneratorMatrix GI)
    (hGI_sys : ∀ (p q : S × ι), GI p (q.1.1, q.2) = if p = q then 1 else 0) (s : ℕ) :
    let hS_code : TauCeti.IsInformationSet C S :=
      (isBlockInformationSet_expandedCode_iff B C S).mp hS
    GI = phiMatMatBasis B hS_code.generatorMatrix ∧
      (twistedFrobeniusMatPow (Fintype.card F) s GI).generatedBy =
        expandedCode B (codeFrobeniusPow F s C) := by
  intro hS_code
  have hS_gen : C.IsGeneratorMatrix hS_code.generatorMatrix := by
    rw [LinearCode.isGeneratorMatrix_iff_forall]
    have h := LinearCode.isGeneratorMatrix_iff_forall.mp
      (Matrix.isGeneratorMatrix_generatedBy hS_code.generatorMatrix)
    simpa only [hS_code.generatedBy_generatorMatrix] using h
  have hPhi_gen : (expandedCode B C).IsGeneratorMatrix (phiMatMatBasis B hS_code.generatorMatrix) :=
    isGeneratorMatrix_phiMatMatBasis B hS_gen
  have hGI_eq : GI = phiMatMatBasis B hS_code.generatorMatrix := by
    ext ⟨r, i⟩ ⟨c, j⟩
    have hrow_mem : GI.row (r, i) ∈ expandedCode B C := by
      simpa [Matrix.single_vecMul] using
        (LinearCode.isGeneratorMatrix_iff_forall.mp hGI_gen).2 (Pi.single (r, i) 1)
    have hrow_mem' : (phiMatMatBasis B hS_code.generatorMatrix).row (r, i) ∈ expandedCode B C := by
      simpa [Matrix.single_vecMul] using
        (LinearCode.isGeneratorMatrix_iff_forall.mp hPhi_gen).2 (Pi.single (r, i) 1)
    have heq_sub : (⟨GI.row (r, i), hrow_mem⟩ : expandedCode B C) =
        ⟨(phiMatMatBasis B hS_code.generatorMatrix).row (r, i), hrow_mem'⟩ := by
      apply (TauCeti.isInformationSet_def _ _).mp hS |>.1
      ext ⟨⟨q, l⟩, ⟨hq, -⟩⟩
      have h1 : GI (r, i) (q, l) = if (r, i) = (⟨q, hq⟩, l) then 1 else 0 :=
        hGI_sys (r, i) (⟨q, hq⟩, l)
      have h2 : phiMatMatBasis B hS_code.generatorMatrix (r, i) (q, l) =
          if (r, i) = (⟨q, hq⟩, l) then 1 else 0 := by
        have hsub := congrFun (congrFun hS_code.generatorMatrix_submatrix r) ⟨q, hq⟩
        simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply] at hsub
        rw [phiMatMatBasis_apply, hsub]
        by_cases hrq : r = ⟨q, hq⟩
        · subst hrq
          simp [Finsupp.single_apply]
        · have hne_pair : (r, i) ≠ (⟨q, hq⟩, l) := fun h ↦ hrq (Prod.mk.inj h).1
          simp [hrq, hne_pair]
      exact h1.trans h2.symm
    exact congrFun (congrArg Subtype.val heq_sub) (c, j)
  refine ⟨hGI_eq, ?_⟩
  rw [hGI_eq, twistedFrobeniusMatPow_phiMatMatBasis]
  let M' := matFrobeniusPow (Fintype.card F) s hS_code.generatorMatrix
  have hmat_gen : (codeFrobeniusPow F s C).IsGeneratorMatrix M' := by
    rw [LinearCode.isGeneratorMatrix_iff_forall]
    have h := LinearCode.isGeneratorMatrix_iff_forall.mp (Matrix.isGeneratorMatrix_generatedBy M')
    simpa only [M', generatedBy_matFrobeniusPow, hS_code.generatedBy_generatorMatrix] using h
  have hphi := isGeneratorMatrix_phiMatMatBasis B hmat_gen
  rw [LinearCode.isGeneratorMatrix_iff_forall] at hphi
  have hgenM := LinearCode.isGeneratorMatrix_iff_forall.mp
    (Matrix.isGeneratorMatrix_generatedBy (phiMatMatBasis B M'))
  apply le_antisymm
  · intro v hv
    obtain ⟨a, rfl⟩ := hgenM.1 v hv
    exact hphi.2 a
  · intro v hv
    obtain ⟨a, rfl⟩ := hphi.1 v hv
    exact hgenM.2 a

private lemma expandedCode_sup {κ : Type*} [Finite ι]
    (B : Module.Basis ι F E) (C₁ C₂ : LinearCode E κ) :
    expandedCode B (C₁ ⊔ C₂) = expandedCode B C₁ ⊔ expandedCode B C₂ := by
  apply le_antisymm
  · rintro c ⟨v, hv, rfl⟩
    change v ∈ C₁ ⊔ C₂ at hv
    rw [Submodule.mem_sup] at hv
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := hv
    rw [map_add]
    exact Submodule.add_mem_sup ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, rfl⟩
  · refine sup_le ?_ ?_
    · rintro c ⟨v, hv, rfl⟩
      exact ⟨v, Submodule.mem_sup_left hv, rfl⟩
    · rintro c ⟨v, hv, rfl⟩
      exact ⟨v, Submodule.mem_sup_right hv, rfl⟩

private lemma expandedCode_iSup_Iic {κ : Type*} [Finite ι]
    (B : Module.Basis ι F E) (P : ℕ → LinearCode E κ) (i : ℕ) :
    ((⨆ r ∈ Finset.Iic i, expandedCode B (P r)) : LinearCode F (κ × ι)) =
      expandedCode B ((⨆ r ∈ Finset.Iic i, P r) : LinearCode E κ) := by
  induction i with
  | zero =>
    have hiic0 : Finset.Iic (0 : ℕ) = {0} := by ext x; simp
    simp [hiic0]
  | succ i ih =>
    have hiic : Finset.Iic (i + 1) = insert (i + 1) (Finset.Iic i) := by
      ext x
      simp only [Finset.mem_Iic, Finset.mem_insert]
      omega
    rw [hiic, Finset.iSup_insert, Finset.iSup_insert, ih, expandedCode_sup]

/-- **Proposition 7 (`\label{egabidulin}` / `\label{proposition7}`, `main.tex` lines 474–489)**:
Let $\mathcal{G} = \mathrm{Gab}_{n, k}(\bm{g}) \subseteq E^{\mathrm{Fin}\ n}$ ($1 \le k \le n$,
$w_R(\bm{g}) = n$) and let $\widehat{\mathcal{G}} = \phi_{\mathcal{B}}(\mathcal{G}) \subseteq
F^{\mathrm{Fin}\ n \times \iota}$ ($m = |\iota|$). Since $\widehat{\mathcal{G}}^{(r)} =
\phi_{\mathcal{B}}(\mathcal{G}^{[r]})$, for every $i \in \mathbb{N}$,
$$\dim_F(\widehat{\mathcal{G}} + \widehat{\mathcal{G}}^{(1)} + \cdots +
\widehat{\mathcal{G}}^{(i)}) = \min(nm, (k + i)m).$$ -/
theorem finrank_sup_expandedGabidulin_twistedFrobenius [Fintype F] [Fintype ι]
    (B : Module.Basis ι F E)
    {n k : ℕ} {g : Fin n → E} (hg : rankWeight F g = n) (hk : 1 ≤ k) (i : ℕ) :
    Module.finrank F
      ((⨆ r ∈ Finset.Iic i, expandedCode B (codeFrobeniusPow F r (gabidulinCode F k g))) :
        LinearCode F (Fin n × ι)) =
      min (n * Fintype.card ι) ((k + i) * Fintype.card ι) := by
  rw [expandedCode_iSup_Iic, finrank_expandedCode,
    finrank_sup_codeFrobeniusPow_gabidulinCode hg hk i]
  rcases le_total n (k + i) with hle | hle
  · rw [Nat.min_eq_left hle, Nat.min_eq_left (Nat.mul_le_mul_right _ hle), mul_comm]
  · rw [Nat.min_eq_right hle, Nat.min_eq_right (Nat.mul_le_mul_right _ hle), mul_comm]

/-- **Proposition 8 (`\label{proposition8}`, `main.tex` lines 491–499)**:
For any $[n, k]$ code $\mathcal{C} \subseteq E^{\mathrm{Fin}\ n}$ with expanded code
$\widehat{\mathcal{C}} = \phi_{\mathcal{B}}(\mathcal{C})$,
$$\dim_F(\widehat{\mathcal{C}} + \widehat{\mathcal{C}}^{(1)} + \cdots +
\widehat{\mathcal{C}}^{(i)}) = m \cdot \dim_E(\mathcal{C} + \mathcal{C}^{[1]} + \cdots +
\mathcal{C}^{[i]}),$$
which equals $\min(nm, k(i + 1)m)$ whenever $\mathcal{C}$ has generic Frobenius sum
dimension $\min(n, k(i + 1))$. -/
theorem finrank_sup_expandedCode_twistedFrobenius_eq [Fintype F] [Fintype ι]
    (B : Module.Basis ι F E)
    {n : ℕ} (C : LinearCode E (Fin n)) (i : ℕ)
    (hgen : HasGenericFrobeniusSumDim (F := F) i C) :
    Module.finrank F
      ((⨆ r ∈ Finset.Iic i, expandedCode B (codeFrobeniusPow F r C)) :
        LinearCode F (Fin n × ι)) =
      min (n * Fintype.card ι) (Module.finrank E C * (i + 1) * Fintype.card ι) := by
  rw [expandedCode_iSup_Iic, finrank_expandedCode, hgen]
  rcases le_total n (Module.finrank E C * (i + 1)) with hle | hle
  · rw [Nat.min_eq_left hle, Nat.min_eq_left (Nat.mul_le_mul_right _ hle), mul_comm]
  · rw [Nat.min_eq_right hle, Nat.min_eq_right (Nat.mul_le_mul_right _ hle), mul_comm]

/-- **Heuristic (`main.tex` lines 503–507)**:
Predicate expressing the random-code twisted-Frobenius heuristic
$\dim_{\mathbb{F}_q}(\mathcal{C} + \mathcal{C}^{(1)} + \cdots + \mathcal{C}^{(i)}) =
\min(nm, k(i + 1)m)$ for an $[nm, km]$ linear code $\mathcal{C} \subseteq \mathbb{F}_q^{nm}$. -/
def TwistedFrobeniusHeuristic (m n k i : ℕ)
    (C : LinearCode F (Fin n × Fin m))
    (Csup : ℕ → LinearCode F (Fin n × Fin m)) : Prop :=
  Csup 0 = C ∧
    Module.finrank F
      ((⨆ r ∈ Finset.Iic i, Csup r) : LinearCode F (Fin n × Fin m)) =
      min (n * m) (k * (i + 1) * m)

end TwistedFrobenius

/-! ### 3. Section 6.3: MinRank reductions and combinatorial bounds -/

section GenericAttacks

variable {F : Type*} [Field F]

/-- **Section 6.3 (`main.tex` line 512)**:
The $F$-linear isomorphism $\sigma_n : F^{\mathrm{Fin}\ n \times \mathrm{Fin}\ s} \simeq_F
\mathcal{M}_{n, s}(F)$ reshaping a block vector $\bm{x} = (\bm{x}_1, \dots, \bm{x}_n)$ into
an $n \times s$ matrix whose $j$-th row is $\bm{x}_j$. -/
def sigmaBlockMap (n s : ℕ) : (Fin n × Fin s → F) ≃ₗ[F] Matrix (Fin n) (Fin s) F where
  toFun x := Matrix.of fun j i ↦ x (j, i)
  invFun M p := M p.1 p.2
  map_add' x y := by
    ext j i
    rfl
  map_smul' c x := by
    ext j i
    rfl
  left_inv x := by
    ext ⟨j, i⟩
    rfl
  right_inv M := by
    ext j i
    rfl

/-- Entry formula for `sigmaBlockMap`. -/
@[simp, grind =]
theorem sigmaBlockMap_apply (n s : ℕ) (x : Fin n × Fin s → F) (j : Fin n) (i : Fin s) :
    sigmaBlockMap n s x j i = x (j, i) := rfl

/-- Rank weight $w_R(\bm{x}) = \mathrm{Rank}(\sigma_n(\bm{x}))$ of a block vector
$\bm{x} \in F^{\mathrm{Fin}\ n \times \mathrm{Fin}\ s}$ (`main.tex` line 514). -/
def blockVecRankWeight {n s : ℕ} (x : Fin n × Fin s → F) : ℕ :=
  (sigmaBlockMap (F := F) n s x).rank

/-- **Section 6.3 (Reducing Proposal I to MinRank, `main.tex` line 516)**:
For a valid ciphertext $\bm{y} = \bm{u} G_{pub} + \bm{e}$ in Proposal I with
$w_R(\bm{e}) \le t$ and $N = \lambda n$, setting $M_0 = \sigma_n(\bm{y})$ and
$M_{i + 1} = \sigma_n(\mathrm{row}_i(G_{pub}))$ for $0 \le i < K$, the nonzero vector
$a = (1, -u_0, \dots, -u_{K - 1}) \in F^{\mathrm{Fin}\ (K + 1)}$ ($a_0 = 1 \neq 0$) solves the
MinRank instance $(M_0, M_1, \dots, M_K; t)$ over $\mathcal{M}_{n, \lambda}(F)$. -/
theorem proposal1_reduces_to_minRank {n lam K t : ℕ}
    (Gpub : Matrix (Fin K) (Fin n × Fin lam) F)
    (u : Fin K → F) (e : Fin n × Fin lam → F) (he : blockVecRankWeight e ≤ t) :
    let y : Fin n × Fin lam → F := u ᵥ* Gpub + e
    let M : Fin (K + 1) → Matrix (Fin n) (Fin lam) F :=
      Fin.cases (sigmaBlockMap n lam y) fun i ↦ sigmaBlockMap n lam (Gpub.row i)
    let a : Fin (K + 1) → F := Fin.cons 1 (-u)
    a 0 = 1 ∧ a ≠ 0 ∧ IsMinRankSolution M t a := by
  intro y M a
  have ha0 : a 0 = 1 := rfl
  have hane : a ≠ 0 := fun h ↦ one_ne_zero (ha0.symm.trans (congrFun h 0))
  refine ⟨ha0, hane, ?_⟩
  rw [isMinRankSolution_iff, Fin.sum_univ_succ]
  have h0 : a 0 • M 0 = sigmaBlockMap n lam y := by simp [a, M]
  have htail : ∑ i : Fin K, a i.succ • M i.succ = -sigmaBlockMap n lam (u ᵥ* Gpub) := by
    have hvec : u ᵥ* Gpub = ∑ i : Fin K, u i • Gpub.row i := Matrix.vecMul_eq_sum u Gpub
    rw [hvec, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [a, M, neg_smul]
  rw [h0, htail, ← sub_eq_add_neg, ← map_sub]
  have hy_sub : y - u ᵥ* Gpub = e := add_sub_cancel_left _ _
  rw [hy_sub]
  exact he

/-- **Section 6.3 (Reducing Proposal II to MinRank, `main.tex` line 518)**:
For a valid ciphertext $\bm{y} = \bm{u} G_{pub} + \bm{e}$ in Proposal II with
$w_R(\bm{e}) \le \lambda t$ and $N = m n$, setting $M_0 = \sigma_n(\bm{y})$ and
$M_{i + 1} = \sigma_n(\mathrm{row}_i(G_{pub}))$ for $0 \le i < K$, the nonzero vector
$a = (1, -u_0, \dots, -u_{K - 1}) \in F^{\mathrm{Fin}\ (K + 1)}$ ($a_0 = 1 \neq 0$) solves the
MinRank instance $(M_0, M_1, \dots, M_K; \lambda t)$ over $\mathcal{M}_{n, m}(F)$. -/
theorem proposal2_reduces_to_minRank {n m K lam t : ℕ}
    (Gpub : Matrix (Fin K) (Fin n × Fin m) F)
    (u : Fin K → F) (e : Fin n × Fin m → F) (he : blockVecRankWeight e ≤ lam * t) :
    let y : Fin n × Fin m → F := u ᵥ* Gpub + e
    let M : Fin (K + 1) → Matrix (Fin n) (Fin m) F :=
      Fin.cases (sigmaBlockMap n m y) fun i ↦ sigmaBlockMap n m (Gpub.row i)
    let a : Fin (K + 1) → F := Fin.cons 1 (-u)
    a 0 = 1 ∧ a ≠ 0 ∧ IsMinRankSolution M (lam * t) a :=
  proposal1_reduces_to_minRank Gpub u e he

/-- **Section 6.3.1 (Combinatorial attack on Proposal I, $n > \lambda$, `main.tex` line 525)**:
Linear-system overdetermination bound
$n t' \le m(n - k) \iff t' \le \lfloor m(n - k) / n \rfloor$. -/
theorem proposal1_comb_case1_bound {m n k t' : ℕ} (hn : 1 ≤ n) :
    n * t' ≤ m * (n - k) ↔ t' ≤ (m * (n - k)) / n := by
  rw [mul_comm n t']
  exact (Nat.le_div_iff_mul_le hn).symm

/-- **Section 6.3.1 (Combinatorial attack on Proposal I, $n \le \lambda$, `main.tex` line 527)**:
Linear-system overdetermination bound
$\lambda t' \le m(n - k) \iff t' \le \lfloor m(n - k) / \lambda \rfloor$. -/
theorem proposal1_comb_case2_bound {m n k lam t' : ℕ} (hlam : 1 ≤ lam) :
    lam * t' ≤ m * (n - k) ↔ t' ≤ (m * (n - k)) / lam := by
  rw [mul_comm lam t']
  exact (Nat.le_div_iff_mul_le hlam).symm

/-- **Section 6.3.1 (Combinatorial attack on Proposal II, `main.tex` line 533)**:
Linear-system overdetermination bound
$m \lambda t' \le m(n - k) \iff t' \le \lfloor (n - k) / \lambda \rfloor$. -/
theorem proposal2_comb_bound {m n k lam t' : ℕ} (hm : 1 ≤ m) (hlam : 1 ≤ lam) :
    m * lam * t' ≤ m * (n - k) ↔ t' ≤ (n - k) / lam := by
  rw [mul_assoc, Nat.mul_le_mul_left_iff hm, mul_comm lam t']
  exact (Nat.le_div_iff_mul_le hlam).symm

end GenericAttacks

/-! ### 4. Section 7: Public key size, information rate, and parameters -/

section ParametersAndPerformance

/-- Number of non-systematic $\mathbb{F}_q$-entries $m r (n \lambda - m r)$ ($r = n - k$) in the
public systematic generator matrix of Proposal I (`main.tex` line 541). -/
def proposal1PublicKeyEntries (m n k lam : ℕ) : ℕ :=
  m * (n - k) * (lam * n - m * (n - k))

/-- Information rate $(n \lambda - m r) / (n \lambda)$ ($r = n - k$) of Proposal I
(`main.tex` line 541). -/
def proposal1InfoRate (m n k lam : ℕ) : ℚ :=
  ((lam * n - m * (n - k) : ℕ) : ℚ) / (lam * n : ℚ)

/-- Number of non-systematic $\mathbb{F}_q$-entries $r k m^2$ ($r = n - k$) in the public
systematic generator matrix of Proposal II (`main.tex` line 541). -/
def proposal2PublicKeyEntries (m n k : ℕ) : ℕ :=
  (n - k) * k * m ^ 2

/-- Information rate $k / n$ of Proposal II (`main.tex` line 541). -/
def proposal2InfoRate (n k : ℕ) : ℚ :=
  (k : ℚ) / (n : ℚ)

/-- **Table 2 (`\label{table2}`, `main.tex` lines 554–556)**:
Exact non-systematic $\mathbb{F}_2$-entry counts and byte sizes for Proposal I over $\mathbb{F}_2$.
-/
theorem table2_proposal1_key_entries :
    proposal1PublicKeyEntries 31 31 19 29 = 196044 ∧
      proposal1PublicKeyEntries 38 38 20 36 = 467856 ∧
      proposal1PublicKeyEntries 45 45 25 43 = 931500 := by
  decide

/-- **Table 2 (`\label{table2}`, `main.tex` lines 559–561)**:
Exact non-systematic $\mathbb{F}_2$-entry counts and byte sizes for Proposal II over $\mathbb{F}_2$.
-/
theorem table2_proposal2_key_entries :
    proposal2PublicKeyEntries 56 56 28 = 307328 * 8 ∧
      proposal2PublicKeyEntries 72 72 32 = 829440 * 8 ∧
      proposal2PublicKeyEntries 84 84 40 = 1552320 * 8 := by
  decide

/-- **Table 4 (`\label{table4}`, `main.tex` lines 604–606)**:
Parameter admissibility ($k < n \le m$ and $m(n - k) < \lambda n$) and non-systematic entry
counts for the three suggested parameter sets of Proposal I over $\mathbb{F}_{13}$. -/
theorem table4_proposal1_params :
    (12 < 18 ∧ 18 ≤ 18 ∧ 18 * (18 - 12) < 16 * 18 ∧
      proposal1PublicKeyEntries 18 18 12 16 = 19440) ∧
    (11 < 21 ∧ 21 ≤ 21 ∧ 21 * (21 - 11) < 19 * 21 ∧
      proposal1PublicKeyEntries 21 21 11 19 = 39690) ∧
    (15 < 25 ∧ 25 ≤ 25 ∧ 25 * (25 - 15) < 23 * 25 ∧
      proposal1PublicKeyEntries 25 25 15 23 = 81250) := by
  decide

/-- **Table 4 (`\label{table4}`, `main.tex` lines 609–611)**:
Parameter admissibility ($\lambda \le k < n \le m$) and non-systematic entry counts for the
three suggested parameter sets of Proposal II over $\mathbb{F}_{13}$. -/
theorem table4_proposal2_params :
    (2 ≤ 17 ∧ 17 < 29 ∧ 29 ≤ 29 ∧
      proposal2PublicKeyEntries 29 29 17 = 171564) ∧
    (2 ≤ 21 ∧ 21 < 37 ∧ 37 ≤ 37 ∧
      proposal2PublicKeyEntries 37 37 21 = 459984) ∧
    (2 ≤ 23 ∧ 23 < 43 ∧ 43 ≤ 43 ∧
      proposal2PublicKeyEntries 43 43 23 = 850540) := by
  decide

end ParametersAndPerformance

end Papers.arxiv_2107_01610

end
