module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Soncodi, "Automorphisms of the
   Lattice of Classical Modal Logics", arXiv:2103.12709v1, https://arxiv.org/abs/2103.12709,
   DOI: https://doi.org/10.1007/s11225-015-9638-8. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_12709.PrimeOrbits
public import Papers.arxiv_2103_12709.ContextAutomorphisms
public import Papers.arxiv_2103_12709.LogicAutomorphisms

/-!
# Prime Orbit Permutations, CMM Lattice Automorphisms, and Context CMM Families

Commutation of level-$1$ uniform replacements with level-$0$ uniform substitutions on bounded
modal contexts $\mathbf{E}[v, d]$, induced cardinality-preserving permutations of prime orbits
$\Omega([\mathit{1}])$ under $\mathcal{R}_p(1)$, complete-orbit partitions of prime orbits under
arbitrary (including non-prime) uniform replacements, equivariance of characteristic minmatrices
${}_v^d\llbracket \mathbf{S} \rrbracket$ and invariance of collapse/CMM status, induced lattice
automorphisms of $\mathbf{E}\llbracket v, d \rrbracket$ (achieving all $24$ automorphisms of
$\mathbf{E}\llbracket 0, 1 \rrbracket$), and unique determination of classical modal logics by
their context CMM families $\mathcal{C}(\mathbf{S})$, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_12709.ModalContextE.applySubst_applyUR`,
  `Papers.arxiv_2103_12709.DCFMinterm.preimageSubst_preimageUR`,
  `Papers.arxiv_2103_12709.DCFMinterm.primeSubstEquiv_primeUREquiv`,
  `Papers.arxiv_2103_12709.PrimeOrbit.primeUREquiv`,
  `Papers.arxiv_2103_12709.PrimeOrbit.card_val_primeUREquiv`: commutation of uniform
  replacements with level-$0$ substitutions and induced cardinality-preserving bijections on
  `PrimeOrbit v d`.
- `Papers.arxiv_2103_12709.PrimeOrbit.urOrbitSet`,
  `Papers.arxiv_2103_12709.PrimeOrbit.toFinset_ofFinset_val_applyUR`,
  `Papers.arxiv_2103_12709.PrimeOrbit.disjoint_urOrbitSet_of_ne`,
  `Papers.arxiv_2103_12709.PrimeOrbit.biUnion_univ_urOrbitSet`,
  `Papers.arxiv_2103_12709.PrimeOrbit.exists_nonPrime_urOrbitSet_empty_and_univ`: decomposition
  of transformed prime orbits into pairwise disjoint complete prime orbits exhausting
  `PrimeOrbit v d` under any uniform replacement.
- `Papers.arxiv_2103_12709.cmm_mapLogic`,
  `Papers.arxiv_2103_12709.ModalContextE.logicOf_applyUR_primeUR`,
  `Papers.arxiv_2103_12709.ModalContextE.isCMM_applyUR_primeUR_iff`,
  `Papers.arxiv_2103_12709.ModalContextE.collapses_applyUR_primeUR_iff`,
  `Papers.arxiv_2103_12709.ContextCMM.primeUROrderIso`,
  `Papers.arxiv_2103_12709.ContextCMM.primeUROrderIso_zero_one_bijective`,
  `Papers.arxiv_2103_12709.card_contextCMM_zero_one_orderIso`: equivariance of characteristic
  minmatrices, collapse/CMM invariance, induced CMM lattice automorphisms, and exhaustion of the
  $24$-element automorphism group of $\mathbf{E}\llbracket 0, 1 \rrbracket$.
- `Papers.arxiv_2103_12709.cmmFamily`,
  `Papers.arxiv_2103_12709.cmmFamily_injective`,
  `Papers.arxiv_2103_12709.cmmFamily_eq_iff`,
  `Papers.arxiv_2103_12709.cmmFamily_val_succ_le_promote`,
  `Papers.arxiv_2103_12709.cmmFamily_inf`,
  `Papers.arxiv_2103_12709.val_cmmFamily_inf`,
  `Papers.arxiv_2103_12709.cmmFamily_sup_le`,
  `Papers.arxiv_2103_12709.cmmFamily_mapLogic`: context CMM families $\mathcal{C}(\mathbf{S})$,
  uniqueness determination, promotion compatibility, lattice relations, and prime-UR equivariance.

## Source correspondence

- `ModLogicE-arx-3.tex` (`arXiv:2103.12709v1`), Section 4
  (Theorem 12(b), non-prime UR prime-orbit partition, and Theorem 14, lines 1536–1671) and
  Section 6 (24 distinct automorphisms of the Figure 1 lattice $\mathbf{E}\llbracket 0, 1
  \rrbracket$, line 1836).
- `ModLogicE-arx-3.tex` (`arXiv:2103.12709v1`), Section 5
  (context CMM families $\mathcal{C}(\mathbf{S})$, uniqueness determination, promotion
  compatibility, lattice operations, and $\mathcal{C}_\varrho(\mathbf{S})$ correspondence in
  Theorem 15(a), lines 1686–1775).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_12709

open ModalLogic

/-! ### Prime Orbit Permutations and Uniform Replacement Orbit Partitions -/

section PrimeOrbitPermutationsAndPartitions

namespace ModalContextE

/-- Quotient-level commutation of level-$0$ uniform substitutions $\sigma \in \mathcal{S}(v, 0)$
with level-$1$ uniform replacements $\rho \in \mathcal{R}(1)$ on `ModalContextE v d`:
$(x \circ \sigma) * \rho = (x * \rho) \circ \sigma$. -/
@[grind =] theorem applySubst_applyUR {v d : ℕ} (x : ModalContextE v d) (σ : LevelZeroSubst v)
    (ρ : UniformReplacement) :
    (x.applySubst σ).applyUR ρ = (x.applyUR ρ).applySubst σ := by
  induction x using ModalContextE.ind with
  | h φ hφ =>
    rw [ofFormula_applySubst,
      ofFormula_bindVar_applyUR φ hφ (fun _ hk ↦ σ.toSubst_inContext_zero hk) ρ,
      applyUR_ofFormula, ofFormula_applySubst]

/-- Symmetric form of commutation between `ModalContextE.applyUR` and
`ModalContextE.applySubst`. -/
theorem applyUR_applySubst {v d : ℕ} (x : ModalContextE v d) (ρ : UniformReplacement)
    (σ : LevelZeroSubst v) :
    (x.applyUR ρ).applySubst σ = (x.applySubst σ).applyUR ρ :=
  (applySubst_applyUR x σ ρ).symm

/-- Immunity to a level-$0$ uniform substitution $\sigma$ is preserved and reflected by every
prime uniform replacement $\varrho \in \mathcal{R}_p(1)$. -/
@[simp, grind =] theorem isImmuneTo_applyUR_primeUR_iff {v d : ℕ} {ξ : ModalContextE v d}
    {σ : LevelZeroSubst v} {ϱ : PrimeUR} :
    (ξ.applyUR ϱ.val).IsImmuneTo v d σ ↔ ξ.IsImmuneTo v d σ := by
  rw [isImmuneTo_def, isImmuneTo_def, applyUR_applySubst, ← primeUROrderIso_apply v d ϱ,
    ← primeUROrderIso_apply v d ϱ]
  exact (primeUROrderIso v d ϱ).le_iff_le

/-- Collapse under a level-$0$ uniform substitution $\sigma$ is preserved and reflected by every
prime uniform replacement $\varrho \in \mathcal{R}_p(1)$. -/
@[grind =] theorem collapsesUnder_applyUR_primeUR_iff {v d : ℕ} {ξ : ModalContextE v d}
    {σ : LevelZeroSubst v} {ϱ : PrimeUR} :
    (ξ.applyUR ϱ.val).CollapsesUnder v d σ ↔ ξ.CollapsesUnder v d σ := by
  rw [collapsesUnder_iff_not_isImmuneTo, collapsesUnder_iff_not_isImmuneTo,
    isImmuneTo_applyUR_primeUR_iff]

end ModalContextE

namespace DCFMinterm

/-- Dual minterm preimage commutation between `DCFMinterm.preimageSubst` and
`DCFMinterm.preimageUR`. -/
@[grind =] theorem preimageSubst_preimageUR {v d : ℕ} (σ : LevelZeroSubst v)
    (ρ : UniformReplacement) (ν : DCFMinterm v d) :
    (preimageUR ρ ν).preimageSubst σ = preimageUR ρ (ν.preimageSubst σ) := by
  let μ := (preimageUR ρ ν).preimageSubst σ
  have hmem : ν ∈ (((ModalContextE.ofMinterm μ).applySubst σ).applyUR ρ).toFinset := by
    rw [ModalContextE.mem_toFinset_applyUR_iff, ModalContextE.mem_toFinset_applySubst,
      ModalContextE.toFinset_ofMinterm, Finset.mem_singleton]
  rw [ModalContextE.applySubst_applyUR, ModalContextE.mem_toFinset_applySubst,
    ModalContextE.mem_toFinset_ofMinterm_applyUR_iff] at hmem
  exact hmem.symm

/-- Prime level-$0$ substitutions commute with prime uniform replacements on DCF minterms in
every context $(v, d)$. -/
@[grind =] theorem primeSubstEquiv_primeUREquiv (v d : ℕ) (ς : PrimeSubst v) (ϱ : PrimeUR)
    (μ : DCFMinterm v d) :
    primeSubstEquiv v d ς (primeUREquiv v d ϱ μ) =
      primeUREquiv v d ϱ (primeSubstEquiv v d ς μ) := by
  rw [primeSubstEquiv_def, primeUREquiv_apply, preimageSubst_preimageUR, ← primeSubstEquiv_def,
    ← primeUREquiv_apply]

/-- A prime uniform replacement maps the prime orbit of any minterm $\mu$ onto the prime orbit of
its image `primeUREquiv v d ϱ μ`. -/
@[simp, grind =] theorem image_primeUREquiv_primeOrbit (v d : ℕ) (ϱ : PrimeUR)
    (μ : DCFMinterm v d) :
    (μ.primeOrbit v d).image (primeUREquiv v d ϱ) = (primeUREquiv v d ϱ μ).primeOrbit v d := by
  ext ν; simp only [Finset.mem_image, mem_primeOrbit_iff]
  refine ⟨?_, fun ⟨ς, h⟩ ↦ ⟨primeSubstEquiv v d ς μ, ⟨ς, rfl⟩,
      (primeSubstEquiv_primeUREquiv v d ς ϱ μ).symm.trans h⟩⟩
  rintro ⟨_, ⟨ς, rfl⟩, rfl⟩
  exact ⟨ς, primeSubstEquiv_primeUREquiv v d ς ϱ μ⟩

/-- Prime-orbit membership is preserved and reflected by `DCFMinterm.primeUREquiv`. -/
theorem mem_primeOrbit_primeUREquiv_iff {v d : ℕ} {μ₁ μ₂ : DCFMinterm v d} (ϱ : PrimeUR) :
    primeUREquiv v d ϱ μ₂ ∈ (primeUREquiv v d ϱ μ₁).primeOrbit v d ↔ μ₂ ∈ μ₁.primeOrbit v d := by
  rw [← image_primeUREquiv_primeOrbit, Finset.mem_image]
  exact ⟨fun ⟨_, hτ, hEq⟩ ↦ (primeUREquiv v d ϱ).injective hEq ▸ hτ, fun h ↦ ⟨μ₂, h, rfl⟩⟩

end DCFMinterm

namespace PrimeOrbit

/-- Every prime substitution $\varsigma \in \mathcal{S}_p(v, 0)$ permutes each prime orbit onto
itself. -/
@[simp, grind =] theorem image_primeSubstEquiv_val {v d : ℕ} (ω : PrimeOrbit v d)
    (ς : PrimeSubst v) :
    ω.val.image (DCFMinterm.primeSubstEquiv v d ς) = ω.val := by
  obtain ⟨μ, hω⟩ := ω.prop
  ext ν; rw [hω, Finset.mem_image]; simp only [DCFMinterm.mem_primeOrbit_iff]
  refine ⟨?_, fun ⟨ς', hς'⟩ ↦ ⟨DCFMinterm.primeSubstEquiv v d (ς' * ς⁻¹) μ, ⟨ς' * ς⁻¹, rfl⟩, ?_⟩⟩
  · rintro ⟨_, ⟨ς', rfl⟩, rfl⟩
    exact ⟨ς' * ς, DCFMinterm.primeSubstEquiv_mul ς' ς μ⟩
  · rw [← DCFMinterm.primeSubstEquiv_mul, inv_mul_cancel_right, hς']

/-- The context minmatrix of any prime orbit is invariant under every prime substitution. -/
@[simp, grind =] theorem ofFinset_val_applySubst_primeSubst {v d : ℕ} (ω : PrimeOrbit v d)
    (ς : PrimeSubst v) :
    (ModalContextE.ofFinset ω.val).applySubst ς.val = ModalContextE.ofFinset ω.val := by
  apply ModalContextE.toFinset_injective
  rw [ModalContextE.toFinset_applySubst_primeSubst, ModalContextE.toFinset_ofFinset,
    image_primeSubstEquiv_val]

private lemma exists_primeOrbit_image_primeUREquiv {v d : ℕ} (ϱ : PrimeUR) (ω : PrimeOrbit v d) :
    ∃ μ' : DCFMinterm v d, ω.val.image (DCFMinterm.primeUREquiv v d ϱ) = μ'.primeOrbit v d := by
  obtain ⟨μ, hω⟩ := ω.prop
  exact ⟨DCFMinterm.primeUREquiv v d ϱ μ, by rw [hω, DCFMinterm.image_primeUREquiv_primeOrbit]⟩

/-- Permutation $f_\varrho : \Omega([\mathit{1}]) \simeq \Omega([\mathit{1}])$ induced on the
prime orbits of context $(v, d)$ by a prime uniform replacement $\varrho \in \mathcal{R}_p(1)$,
sending each prime orbit $\omega$ to $\omega_\varrho = \omega * \varrho$. -/
noncomputable def primeUREquiv (v d : ℕ) (ϱ : PrimeUR) : Equiv.Perm (PrimeOrbit v d) where
  toFun ω := ⟨ω.val.image (DCFMinterm.primeUREquiv v d ϱ),
    exists_primeOrbit_image_primeUREquiv ϱ ω⟩
  invFun ω := ⟨ω.val.image (DCFMinterm.primeUREquiv v d ϱ⁻¹),
    exists_primeOrbit_image_primeUREquiv ϱ⁻¹ ω⟩
  left_inv ω := ext <| by
    dsimp only; rw [Finset.image_image]
    have hcomp : (DCFMinterm.primeUREquiv v d ϱ⁻¹ ∘ DCFMinterm.primeUREquiv v d ϱ) = id :=
      funext fun μ ↦ by
        rw [Function.comp_apply, ← DCFMinterm.primeUREquiv_mul, mul_inv_cancel,
          DCFMinterm.primeUREquiv_one, Equiv.Perm.one_apply, id_eq]
    rw [hcomp, Finset.image_id]
  right_inv ω := ext <| by
    dsimp only; rw [Finset.image_image]
    have hcomp : (DCFMinterm.primeUREquiv v d ϱ ∘ DCFMinterm.primeUREquiv v d ϱ⁻¹) = id :=
      funext fun μ ↦ by
        rw [Function.comp_apply, ← DCFMinterm.primeUREquiv_mul, inv_mul_cancel,
          DCFMinterm.primeUREquiv_one, Equiv.Perm.one_apply, id_eq]
    rw [hcomp, Finset.image_id]

@[simp, grind =] theorem val_primeUREquiv (v d : ℕ) (ϱ : PrimeUR) (ω : PrimeOrbit v d) :
    (primeUREquiv v d ϱ ω).val = ω.val.image (DCFMinterm.primeUREquiv v d ϱ) := by rfl

/-- The context minmatrix of `PrimeOrbit.primeUREquiv v d ϱ ω` equals the $\varrho$-image of the
context minmatrix of `ω`. -/
theorem ofFinset_val_primeUREquiv (v d : ℕ) (ϱ : PrimeUR) (ω : PrimeOrbit v d) :
    ModalContextE.ofFinset (primeUREquiv v d ϱ ω).val =
      (ModalContextE.ofFinset ω.val).applyUR ϱ.val := by
  rw [ModalContextE.ofFinset_applyUR_primeUR, val_primeUREquiv]

@[simp, grind =] theorem primeUREquiv_ofMinterm (v d : ℕ) (ϱ : PrimeUR) (μ : DCFMinterm v d) :
    primeUREquiv v d ϱ (ofMinterm v d μ) = ofMinterm v d (DCFMinterm.primeUREquiv v d ϱ μ) :=
  ext (by
    rw [val_primeUREquiv, val_ofMinterm, val_ofMinterm, DCFMinterm.image_primeUREquiv_primeOrbit])
@[simp] theorem primeUREquiv_symm (v d : ℕ) (ϱ : PrimeUR) :
    (primeUREquiv v d ϱ).symm = primeUREquiv v d ϱ⁻¹ := by ext ω μ; rfl
@[simp] theorem primeUREquiv_inv (v d : ℕ) (ϱ : PrimeUR) :
    (primeUREquiv v d ϱ)⁻¹ = primeUREquiv v d ϱ⁻¹ := by ext ω μ; rfl
@[simp] theorem primeUREquiv_one (v d : ℕ) : primeUREquiv v d 1 = 1 := by ext ω μ; simp

/-- Right-action composition law for `PrimeOrbit.primeUREquiv`:
`primeUREquiv v d (ϱ₁ * ϱ₂) ω = primeUREquiv v d ϱ₂ (primeUREquiv v d ϱ₁ ω)`. -/
theorem primeUREquiv_mul (v d : ℕ) (ϱ₁ ϱ₂ : PrimeUR) (ω : PrimeOrbit v d) :
    primeUREquiv v d (ϱ₁ * ϱ₂) ω = primeUREquiv v d ϱ₂ (primeUREquiv v d ϱ₁ ω) := by
  ext μ; simp only [val_primeUREquiv, Finset.mem_image]
  exact ⟨fun ⟨τ, hτ, hEq⟩ ↦ ⟨_, ⟨τ, hτ, rfl⟩, by rwa [← DCFMinterm.primeUREquiv_mul]⟩,
    fun ⟨_, ⟨τ, hτ, rfl⟩, hEq⟩ ↦ ⟨τ, hτ, (DCFMinterm.primeUREquiv_mul v d ϱ₁ ϱ₂ τ).trans hEq⟩⟩

/-- At modal degree $0$, every prime uniform replacement acts trivially on `PrimeOrbit v 0`. -/
@[simp] theorem primeUREquiv_zero (v : ℕ) (ϱ : PrimeUR) : primeUREquiv v 0 ϱ = 1 := by
  ext ω μ; simp [DCFMinterm.primeUREquiv_zero]

/-- Prime uniform replacements preserve the minterm cardinality of every prime orbit in context
$(v, d)$. -/
theorem card_val_primeUREquiv (v d : ℕ) (ϱ : PrimeUR) (ω : PrimeOrbit v d) :
    (primeUREquiv v d ϱ ω).val.card = ω.val.card := by
  rw [val_primeUREquiv,
    Finset.card_image_of_injective _ (DCFMinterm.primeUREquiv v d ϱ).injective]

/-- Set $f_\rho(\omega) \subseteq \Omega([\mathit{1}])$ of complete prime orbits contained in the
$\rho$-image of a prime orbit $\omega \in \Omega([\mathit{1}])$ under an arbitrary (possibly
non-prime) uniform replacement $\rho \in \mathcal{R}(1)$. -/
noncomputable def urOrbitSet {v d : ℕ} (ρ : UniformReplacement) (ω : PrimeOrbit v d) :
    Finset (PrimeOrbit v d) :=
  ((ModalContextE.ofFinset ω.val).applyUR ρ).primeOrbits v d
lemma urOrbitSet_def {v d : ℕ} (ρ : UniformReplacement) (ω : PrimeOrbit v d) :
    ω.urOrbitSet ρ = ((ModalContextE.ofFinset ω.val).applyUR ρ).primeOrbits v d := by rfl
@[simp, grind =] theorem mem_urOrbitSet_iff {v d : ℕ} {ρ : UniformReplacement}
    {ω ω' : PrimeOrbit v d} :
    ω' ∈ ω.urOrbitSet ρ ↔ ω'.val ⊆ ((ModalContextE.ofFinset ω.val).applyUR ρ).toFinset := by
  rw [urOrbitSet_def, ModalContextE.mem_primeOrbits_iff]

/-- Universal preimage characterization of `PrimeOrbit.urOrbitSet`: $\omega' \in f_\rho(\omega)$
iff `DCFMinterm.preimageUR ρ` maps every minterm of $\omega'$ into $\omega$. -/
theorem mem_urOrbitSet_iff_forall_preimageUR {v d : ℕ} {ρ : UniformReplacement}
    {ω ω' : PrimeOrbit v d} :
    ω' ∈ ω.urOrbitSet ρ ↔ ∀ ν ∈ ω'.val, DCFMinterm.preimageUR ρ ν ∈ ω.val := by
  rw [mem_urOrbitSet_iff, Finset.subset_iff]
  exact forall₂_congr fun _ _ ↦ by
    rw [ModalContextE.mem_toFinset_applyUR_iff, ModalContextE.toFinset_ofFinset]

/-- Existential preimage characterization of `PrimeOrbit.urOrbitSet`: because uniform
replacements commute with prime substitutions, a prime orbit $\omega'$ lies completely in
$\omega * \rho$ as soon as a single minterm of $\omega'$ has its $\rho$-preimage in $\omega$. -/
theorem mem_urOrbitSet_iff_exists_preimageUR {v d : ℕ} {ρ : UniformReplacement}
    {ω ω' : PrimeOrbit v d} :
    ω' ∈ ω.urOrbitSet ρ ↔ ∃ ν ∈ ω'.val, DCFMinterm.preimageUR ρ ν ∈ ω.val := by
  rw [mem_urOrbitSet_iff_forall_preimageUR]
  refine ⟨fun h ↦ let ⟨ν, hν⟩ := ω'.nonempty; ⟨ν, hν, h ν hν⟩, ?_⟩
  rintro ⟨ν₀, hν₀, hpre₀⟩ ν hν
  obtain ⟨μ', hω'⟩ := ω'.prop
  have hω'₀ : ω'.val = ν₀.primeOrbit v d :=
    hω'.trans (DCFMinterm.primeOrbit_eq_of_mem (hω' ▸ hν₀)).symm
  obtain ⟨ς, rfl⟩ := DCFMinterm.mem_primeOrbit_iff.mp (hω'₀ ▸ hν)
  rw [DCFMinterm.primeSubstEquiv_def, ← DCFMinterm.preimageSubst_preimageUR,
    ← DCFMinterm.primeSubstEquiv_def, ← image_primeSubstEquiv_val ω ς]
  exact Finset.mem_image.mpr ⟨_, hpre₀, rfl⟩

/-- Complete-orbit decomposition under arbitrary uniform replacements: for every uniform
replacement `ρ` and prime orbit `ω`, the minmatrix of `(ModalContextE.ofFinset ω.val).applyUR ρ`
is the union of the complete prime orbits in `ω.urOrbitSet ρ`. -/
theorem toFinset_ofFinset_val_applyUR {v d : ℕ} (ρ : UniformReplacement) (ω : PrimeOrbit v d) :
    ((ModalContextE.ofFinset ω.val).applyUR ρ).toFinset =
      (ω.urOrbitSet ρ).biUnion (fun ω' ↦ ω'.val) := by
  ext ν
  rw [ModalContextE.mem_toFinset_applyUR_iff, ModalContextE.toFinset_ofFinset, Finset.mem_biUnion]
  have hself : ν ∈ (ofMinterm v d ν).val := (val_ofMinterm v d ν).symm ▸ ν.mem_primeOrbit_self v d
  exact ⟨fun hν ↦ ⟨ofMinterm v d ν,
      mem_urOrbitSet_iff_exists_preimageUR.mpr ⟨ν, hself, hν⟩, hself⟩,
    fun ⟨_, hω', hνω'⟩ ↦ mem_urOrbitSet_iff_forall_preimageUR.mp hω' ν hνω'⟩

/-- Distinct prime orbits map to disjoint sets of complete prime orbits under any uniform
replacement `ρ`. -/
theorem disjoint_urOrbitSet_of_ne {v d : ℕ} (ρ : UniformReplacement)
    {ω₁ ω₂ : PrimeOrbit v d} (hne : ω₁ ≠ ω₂) :
    Disjoint (ω₁.urOrbitSet ρ) (ω₂.urOrbitSet ρ) := by
  rw [Finset.disjoint_left]; intro ω' h₁ h₂
  obtain ⟨ν, hν⟩ := ω'.nonempty
  exact Finset.disjoint_left.mp (disjoint_of_ne hne)
    (mem_urOrbitSet_iff_forall_preimageUR.mp h₁ ν hν)
    (mem_urOrbitSet_iff_forall_preimageUR.mp h₂ ν hν)

/-- For every uniform replacement `ρ`, the sets `ω.urOrbitSet ρ` over all prime orbits
`ω : PrimeOrbit v d` cover `Finset.univ : Finset (PrimeOrbit v d)`. -/
@[simp] theorem biUnion_univ_urOrbitSet (v d : ℕ) (ρ : UniformReplacement) :
    (Finset.univ : Finset (PrimeOrbit v d)).biUnion (fun ω ↦ ω.urOrbitSet ρ) = Finset.univ := by
  ext ω'; rw [Finset.mem_biUnion]
  refine ⟨fun _ ↦ Finset.mem_univ ω', fun _ ↦ ?_⟩
  obtain ⟨ν, hν⟩ := ω'.nonempty
  refine ⟨ofMinterm v d (DCFMinterm.preimageUR ρ ν), Finset.mem_univ _,
    mem_urOrbitSet_iff_exists_preimageUR.mpr ⟨ν, hν, ?_⟩⟩
  rw [val_ofMinterm]; exact (DCFMinterm.preimageUR ρ ν).mem_primeOrbit_self v d

/-- When $\varrho \in \mathcal{R}_p(1)$ is a prime uniform replacement, `ω.urOrbitSet ϱ.val` is
the singleton `{PrimeOrbit.primeUREquiv v d ϱ ω}`. -/
@[simp] theorem urOrbitSet_primeUR (v d : ℕ) (ϱ : PrimeUR) (ω : PrimeOrbit v d) :
    ω.urOrbitSet ϱ.val = {primeUREquiv v d ϱ ω} := by
  ext ω'
  rw [mem_urOrbitSet_iff, ← ofFinset_val_primeUREquiv, ModalContextE.toFinset_ofFinset,
    Finset.mem_singleton]
  refine ⟨fun hsub ↦ ?_, fun hEq ↦ hEq ▸ Finset.Subset.refl _⟩
  obtain ⟨ν, hν⟩ := ω'.nonempty
  exact Classical.byContradiction fun hne ↦
    Finset.disjoint_left.mp (disjoint_of_ne hne) hν (hsub hν)

/-- Sharpness witness for `PrimeOrbit.urOrbitSet` under non-prime uniform replacements: there
exists a non-invertible uniform replacement `ρ` in context $(0, 1)$ sending one prime orbit to
`∅` and another prime orbit to all $4$ prime orbits (`Finset.univ`). -/
theorem exists_nonPrime_urOrbitSet_empty_and_univ :
    ∃ ρ : UniformReplacement, ¬ IsUnit ρ ∧
      ∃ ω₁ ω₂ : PrimeOrbit 0 1, ω₁.urOrbitSet ρ = ∅ ∧ ω₂.urOrbitSet ρ = Finset.univ := by
  obtain ⟨ρ, hnotUnit, μ₁, μ₂, h₁, h₂⟩ :=
    ModalContextE.exists_nonPrime_ofMinterm_applyUR_eq_bot_and_top
  have horb : ∀ μ : DCFMinterm 0 1, (ofMinterm 0 1 μ).val = {μ} := fun μ ↦ by
    ext ν; rw [val_ofMinterm, DCFMinterm.mem_primeOrbit_iff, Finset.mem_singleton]
    refine ⟨fun ⟨ς, hςEq⟩ ↦ ?_, fun hEq ↦ ⟨1, hEq ▸ DCFMinterm.primeSubstEquiv_one 0 1 μ⟩⟩
    have hς : ς = 1 := (PrimeSubst.mulEquivPermFin 0).injective <| by
      rw [map_one]; exact Equiv.ext fun _ ↦ Fin.ext (by omega)
    rwa [hς, DCFMinterm.primeSubstEquiv_one, eq_comm] at hςEq
  refine ⟨ρ, hnotUnit, ofMinterm 0 1 μ₁, ofMinterm 0 1 μ₂, ?_, ?_⟩
  · ext ω'
    rw [mem_urOrbitSet_iff, horb μ₁, ← ModalContextE.ofMinterm_def, h₁,
      ModalContextE.toFinset_bot, Finset.subset_empty]
    simp [ω'.nonempty.ne_empty]
  · rw [urOrbitSet_def, horb μ₂, ← ModalContextE.ofMinterm_def, h₂, ModalContextE.primeOrbits_top]

end PrimeOrbit

namespace ModalContextE

/-- Prime uniform replacements transport the set of complete prime orbits of any context element
$\xi \in \mathbf{E}[v, d]$ via `PrimeOrbit.primeUREquiv v d ϱ`. -/
theorem primeOrbits_applyUR_primeUR {v d : ℕ} (ξ : ModalContextE v d) (ϱ : PrimeUR) :
    (ξ.applyUR ϱ.val).primeOrbits v d =
      (ξ.primeOrbits v d).image (PrimeOrbit.primeUREquiv v d ϱ) := by
  ext ω'; rw [mem_primeOrbits_iff, toFinset_applyUR_primeUR, Finset.mem_image]
  refine ⟨fun hsub ↦ ⟨PrimeOrbit.primeUREquiv v d ϱ⁻¹ ω', ?_, ?_⟩, ?_⟩
  · rw [mem_primeOrbits_iff, PrimeOrbit.val_primeUREquiv, Finset.image_subset_iff]
    intro ν hν
    obtain ⟨μ, hμ, hEq⟩ := Finset.mem_image.mp (hsub hν)
    rwa [← hEq, ← DCFMinterm.primeUREquiv_mul, mul_inv_cancel, DCFMinterm.primeUREquiv_one,
      Equiv.Perm.one_apply]
  · rw [← PrimeOrbit.primeUREquiv_mul, inv_mul_cancel, PrimeOrbit.primeUREquiv_one,
      Equiv.Perm.one_apply]
  · rintro ⟨ω, hω, rfl⟩
    exact Finset.image_subset_image (mem_primeOrbits_iff.mp hω)

/-- Prime uniform replacements preserve the number of complete prime orbits contained in any
context element $\xi \in \mathbf{E}[v, d]$. -/
@[simp] theorem card_primeOrbits_applyUR_primeUR {v d : ℕ} (ξ : ModalContextE v d) (ϱ : PrimeUR) :
    ((ξ.applyUR ϱ.val).primeOrbits v d).card = (ξ.primeOrbits v d).card := by
  rw [primeOrbits_applyUR_primeUR,
    Finset.card_image_of_injective _ (PrimeOrbit.primeUREquiv v d ϱ).injective]

end ModalContextE

end PrimeOrbitPermutationsAndPartitions

/-! ### Characteristic Minmatrix Equivariance and CMM Lattice Automorphisms -/

section CMMLatticeAutomorphisms

namespace ModalContextE

/-- Canonical-representative theoremhood correspondence under `PrimeUR.mapLogic` and
`ModalContextE.applyUR`: `(ξ.applyUR ϱ.val).rep ∈ ϱ.mapLogic S` iff `ξ.rep ∈ S`. -/
@[simp, grind =] theorem rep_applyUR_primeUR_mem_mapLogic_iff {v d : ℕ} (ξ : ModalContextE v d)
    (ϱ : PrimeUR) (S : ClassicalModalLogic ℕ) :
    (ξ.applyUR ϱ.val).rep ∈ ϱ.mapLogic S ↔ ξ.rep ∈ S := by
  rw [PrimeUR.rep_mem_mapLogic_iff]
  have heq : S.Equiv (ϱ⁻¹.val.applyFormula (ξ.applyUR ϱ.val).rep) ξ.rep := by
    have h₁ := ((ξ.applyUR ϱ.val).equiv_rep_applyUR ϱ⁻¹.val)
    rw [applyUR_mul, Units.mul_inv, applyUR_one] at h₁
    exact equiv_of_bot h₁ S
  exact ⟨heq.mp, heq.mpr⟩

/-- Equivariance of the associated $\mathbf{E}[v, d]$ axiomatic system under prime uniform
replacements: `(ξ.applyUR ϱ.val).logicOf v d = ϱ.mapLogic (ξ.logicOf v d)`. -/
@[simp, grind =] theorem logicOf_applyUR_primeUR {v d : ℕ} (ξ : ModalContextE v d)
    (ϱ : PrimeUR) :
    (ξ.applyUR ϱ.val).logicOf v d = ϱ.mapLogic (ξ.logicOf v d) := by
  rw [logicOf_def, logicOf_def, PrimeUR.mapLogic_extend, Set.image_singleton]
  have heq := ξ.equiv_rep_applyUR ϱ.val
  refine le_antisymm
    (ClassicalModalLogic.extend_le_iff.mpr (Set.singleton_subset_iff.mpr
      ((equiv_of_bot heq _).mp (ClassicalModalLogic.subset_extend _ (Set.mem_singleton _)))))
    (ClassicalModalLogic.extend_le_iff.mpr (Set.singleton_subset_iff.mpr
      ((equiv_of_bot heq _).mpr (ClassicalModalLogic.subset_extend _ (Set.mem_singleton _)))))

end ModalContextE

/-- Equivariance of characteristic minmatrices under prime uniform replacements:
${}_v^d\llbracket \mathbf{S}_\varrho \rrbracket = {}_v^d\llbracket \mathbf{S} \rrbracket *
\varrho$. -/
@[simp, grind =] theorem cmm_mapLogic (v d : ℕ) (ϱ : PrimeUR) (S : ClassicalModalLogic ℕ) :
    cmm v d (ϱ.mapLogic S) = (cmm v d S).applyUR ϱ.val := by
  have hiff : ∀ x : ModalContextE v d,
      cmm v d (ϱ.mapLogic S) ≤ x ↔ (cmm v d S).applyUR ϱ.val ≤ x := fun x ↦ by
    have heq := equiv_of_bot (x.equiv_rep_applyUR ϱ⁻¹.val) S
    rw [← rep_mem_iff_cmm_le, PrimeUR.rep_mem_mapLogic_iff,
      show (ϱ⁻¹.val.applyFormula x.rep ∈ S ↔ (x.applyUR ϱ⁻¹.val).rep ∈ S) from ⟨heq.mp, heq.mpr⟩,
      rep_mem_iff_cmm_le]
    exact ⟨fun h ↦ by
        simpa only [ModalContextE.applyUR_mul, Units.inv_mul, ModalContextE.applyUR_one] using
          ModalContextE.applyUR_le_of_le h ϱ.val,
      fun h ↦ by
        simpa only [ModalContextE.applyUR_mul, Units.mul_inv, ModalContextE.applyUR_one] using
          ModalContextE.applyUR_le_of_le h ϱ⁻¹.val⟩
  exact le_antisymm ((hiff _).mpr le_rfl) ((hiff _).mp le_rfl)

namespace ModalContextE

/-- Every context minmatrix $\xi \in \mathbf{E}[v, d]$ collapses to a CMM that transforms
equivariantly under $\varrho \in \mathcal{R}_p(1)$. -/
theorem cmm_logicOf_applyUR_primeUR {v d : ℕ} (ξ : ModalContextE v d) (ϱ : PrimeUR) :
    cmm v d ((ξ.applyUR ϱ.val).logicOf v d) = (cmm v d (ξ.logicOf v d)).applyUR ϱ.val := by
  rw [logicOf_applyUR_primeUR, cmm_mapLogic]

/-- Prime uniform replacements preserve and reflect Characteristic Minmatrices in every context
$(v, d)$: $(\xi * \varrho).\mathrm{IsCMM}\ v\ d \iff \xi.\mathrm{IsCMM}\ v\ d$. -/
@[simp, grind =] theorem isCMM_applyUR_primeUR_iff {v d : ℕ} {ξ : ModalContextE v d}
    {ϱ : PrimeUR} :
    (ξ.applyUR ϱ.val).IsCMM v d ↔ ξ.IsCMM v d := by
  rw [isCMM_iff_cmm_logicOf_eq, isCMM_iff_cmm_logicOf_eq, cmm_logicOf_applyUR_primeUR,
    ← primeUROrderIso_apply v d ϱ, ← primeUROrderIso_apply v d ϱ]
  exact (primeUROrderIso v d ϱ).injective.eq_iff

/-- Prime uniform replacements preserve and reflect minmatrix collapse in every context $(v, d)$:
$(\xi * \varrho).\mathrm{Collapses}\ v\ d \iff \xi.\mathrm{Collapses}\ v\ d$. -/
@[simp, grind =] theorem collapses_applyUR_primeUR_iff {v d : ℕ} {ξ : ModalContextE v d}
    {ϱ : PrimeUR} :
    (ξ.applyUR ϱ.val).Collapses v d ↔ ξ.Collapses v d := by
  rw [collapses_iff_not_isCMM, collapses_iff_not_isCMM, isCMM_applyUR_primeUR_iff]

end ModalContextE

namespace ContextCMM

/-- Lattice (order) automorphism $f_\varrho : \mathbf{E}\llbracket v, d \rrbracket \simeq_o
\mathbf{E}\llbracket v, d \rrbracket$ induced on the complete lattice of Characteristic
Minmatrices in context $(v, d)$ by a prime uniform replacement $\varrho \in \mathcal{R}_p(1)$,
sending $\xi \mapsto \xi * \varrho$. -/
def primeUROrderIso (v d : ℕ) (ϱ : PrimeUR) : ContextCMM v d ≃o ContextCMM v d where
  toFun a := ⟨a.val.applyUR ϱ.val, ModalContextE.isCMM_applyUR_primeUR_iff.mpr a.prop⟩
  invFun a := ⟨a.val.applyUR ϱ⁻¹.val, ModalContextE.isCMM_applyUR_primeUR_iff.mpr a.prop⟩
  left_inv a := ext <| by
    dsimp only; rw [ModalContextE.applyUR_mul, Units.mul_inv, ModalContextE.applyUR_one]
  right_inv a := ext <| by
    dsimp only; rw [ModalContextE.applyUR_mul, Units.inv_mul, ModalContextE.applyUR_one]
  map_rel_iff' {a b} := by
    change a.val.applyUR ϱ.val ≤ b.val.applyUR ϱ.val ↔ a.val ≤ b.val
    rw [← ModalContextE.primeUROrderIso_apply v d ϱ, ← ModalContextE.primeUROrderIso_apply v d ϱ]
    exact (ModalContextE.primeUROrderIso v d ϱ).le_iff_le

@[simp, grind =] theorem val_primeUROrderIso_apply (v d : ℕ) (ϱ : PrimeUR) (a : ContextCMM v d) :
    (primeUROrderIso v d ϱ a).val = a.val.applyUR ϱ.val := by rfl
@[grind =] theorem val_primeUROrderIso_symm_apply (v d : ℕ) (ϱ : PrimeUR)
    (a : ContextCMM v d) :
    ((primeUROrderIso v d ϱ).symm a).val = a.val.applyUR ϱ⁻¹.val := by rfl
@[simp] theorem primeUROrderIso_symm (v d : ℕ) (ϱ : PrimeUR) :
    (primeUROrderIso v d ϱ).symm = primeUROrderIso v d ϱ⁻¹ := DFunLike.ext _ _ fun _ ↦ rfl
@[simp] theorem primeUROrderIso_inv (v d : ℕ) (ϱ : PrimeUR) :
    (primeUROrderIso v d ϱ)⁻¹ = primeUROrderIso v d ϱ⁻¹ := DFunLike.ext _ _ fun _ ↦ rfl
@[simp] theorem primeUROrderIso_one (v d : ℕ) : primeUROrderIso v d 1 = 1 :=
  DFunLike.ext _ _ fun a ↦ ext (ModalContextE.applyUR_one a.val)

/-- Diagrammatic composition law for `ContextCMM.primeUROrderIso` via `OrderIso.trans`. -/
theorem primeUROrderIso_mul_trans (v d : ℕ) (ϱ₁ ϱ₂ : PrimeUR) :
    primeUROrderIso v d (ϱ₁ * ϱ₂) = (primeUROrderIso v d ϱ₁).trans (primeUROrderIso v d ϱ₂) :=
  DFunLike.ext _ _ fun a ↦ ext (ModalContextE.applyUR_mul a.val ϱ₁.val ϱ₂.val).symm

/-- Group-multiplication composition law for `ContextCMM.primeUROrderIso` in
`ContextCMM v d ≃o ContextCMM v d`. -/
@[simp] theorem primeUROrderIso_mul (v d : ℕ) (ϱ₁ ϱ₂ : PrimeUR) :
    primeUROrderIso v d (ϱ₁ * ϱ₂) = primeUROrderIso v d ϱ₂ * primeUROrderIso v d ϱ₁ :=
  DFunLike.ext _ _ fun a ↦ ext (ModalContextE.applyUR_mul a.val ϱ₁.val ϱ₂.val).symm

/-- `ContextCMM.primeUROrderIso` preserves `⊥` ($\llbracket \mathbf{F} \rrbracket$). -/
theorem primeUROrderIso_bot (v d : ℕ) (ϱ : PrimeUR) :
    primeUROrderIso v d ϱ ⊥ = ⊥ := (primeUROrderIso v d ϱ).map_bot
/-- `ContextCMM.primeUROrderIso` preserves `⊤` ($\llbracket \mathbf{E} \rrbracket$). -/
theorem primeUROrderIso_top (v d : ℕ) (ϱ : PrimeUR) :
    primeUROrderIso v d ϱ ⊤ = ⊤ := (primeUROrderIso v d ϱ).map_top
/-- `ContextCMM.primeUROrderIso` preserves CMM joins `⊔` (union of minmatrices). -/
theorem primeUROrderIso_sup (v d : ℕ) (ϱ : PrimeUR) (a b : ContextCMM v d) :
    primeUROrderIso v d ϱ (a ⊔ b) = primeUROrderIso v d ϱ a ⊔ primeUROrderIso v d ϱ b :=
  (primeUROrderIso v d ϱ).map_sup a b
/-- `ContextCMM.primeUROrderIso` preserves CMM meets `⊓` (collapsed intersection of CMMs). -/
theorem primeUROrderIso_inf (v d : ℕ) (ϱ : PrimeUR) (a b : ContextCMM v d) :
    primeUROrderIso v d ϱ (a ⊓ b) = primeUROrderIso v d ϱ a ⊓ primeUROrderIso v d ϱ b :=
  (primeUROrderIso v d ϱ).map_inf a b
/-- At modal degree $0$, every prime uniform replacement acts trivially on `ContextCMM v 0`. -/
@[simp] theorem primeUROrderIso_zero (v : ℕ) (ϱ : PrimeUR) : primeUROrderIso v 0 ϱ = 1 :=
  DFunLike.ext _ _ fun a ↦ ext (ModalContextE.applyUR_zero_eq_self a.val ϱ.val)

/-- Faithfulness of `ContextCMM.primeUROrderIso` in every positive-degree context $(v, d + 1)$:
distinct prime uniform replacements induce distinct lattice automorphisms of
$\mathbf{E}\llbracket v, d + 1 \rrbracket$. -/
theorem primeUROrderIso_succ_injective (v d : ℕ) :
    Function.Injective (primeUROrderIso v (d + 1)) := by
  intro ϱ₁ ϱ₂ hEq
  refine PrimeUR.mulEquivPermE01Atom.injective (inv_injective (Equiv.ext fun B ↦ ?_))
  let SB : ClassicalModalLogic ℕ := ClassicalModalLogic.extend {(B.toFormula : ModalFormula ℕ)}
  let aB : ContextCMM v (d + 1) := ⟨cmm v (d + 1) SB, ModalContextE.isCMM_cmm v (d + 1) SB⟩
  have hval : cmm v (d + 1) (ϱ₁.mapLogic SB) = cmm v (d + 1) (ϱ₂.mapLogic SB) := by
    rw [cmm_mapLogic, cmm_mapLogic]
    exact congrArg (fun x : ContextCMM v (d + 1) ↦ x.val) (DFunLike.congr_fun hEq aB)
  have hmem :
      (((PrimeUR.mulEquivPermE01Atom ϱ₁)⁻¹ B).toFormula : ModalFormula ℕ) ∈ ϱ₂.mapLogic SB := by
    rw [mem_iff_cmm_le (E01Atom.toFormula_inContext v d _), ← hval,
      ← mem_iff_cmm_le (E01Atom.toFormula_inContext v d _), PrimeUR.mapLogic_extend_e01Atom]
    exact ClassicalModalLogic.subset_extend _ (Set.mem_singleton _)
  rwa [PrimeUR.mapLogic_extend_e01Atom, E01Atom.toFormula_mem_extend_toFormula_iff] at hmem

/-- Compatibility of `ContextCMM.primeUROrderIso 0 1 ϱ` with
`ContextCMM.orderIsoModalContext01`. -/
theorem orderIsoModalContext01_primeUROrderIso (ϱ : PrimeUR) :
    (primeUROrderIso 0 1 ϱ).trans orderIsoModalContext01 =
      orderIsoModalContext01.trans (ModalContextE.primeUROrderIso 0 1 ϱ) :=
  DFunLike.ext _ _ fun _ ↦ by simp

private lemma isAtom_finset_e01Atom_iff {s : Finset E01Atom} :
    IsAtom s ↔ ∃ A : E01Atom, s = {A} := by
  rw [isAtom_iff_le_of_ge]
  refine ⟨fun ⟨hne, hmin⟩ ↦ ?_, ?_⟩
  · obtain ⟨A, hA⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    exact ⟨A, Finset.Subset.antisymm
      (hmin {A} (Finset.singleton_ne_empty A) (Finset.singleton_subset_iff.mpr hA))
      (Finset.singleton_subset_iff.mpr hA)⟩
  · rintro ⟨A, rfl⟩
    refine ⟨Finset.singleton_ne_empty A, fun t ht hsub ↦ ?_⟩
    obtain ⟨B, hB⟩ := Finset.nonempty_iff_ne_empty.mpr ht
    rw [Finset.mem_singleton.mp (hsub hB)] at hB
    exact Finset.singleton_subset_iff.mpr hB

private noncomputable def orderIsoFinsetE01Atom : ContextCMM 0 1 ≃o Finset E01Atom :=
  (orderIsoModalContext01.trans (ModalContextE.dcfOrderIso 0 1)).trans
    { toFun := fun Φ ↦ Φ.image DCFMinterm.equivE01Atom
      invFun := fun s ↦ s.image DCFMinterm.equivE01Atom.symm
      left_inv := fun Φ ↦ by ext μ; simp [-DCFMinterm.equivE01Atom_apply]
      right_inv := fun s ↦ by ext A; simp
      map_rel_iff' := fun {Φ Ψ} ↦ by
        refine ⟨fun h μ hμ ↦ ?_, Finset.image_subset_image⟩
        obtain ⟨ν, hν, hEq⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem _ hμ))
        rwa [DCFMinterm.equivE01Atom.injective hEq] at hν }

private lemma orderIsoFinsetE01Atom_apply (a : ContextCMM 0 1) :
    orderIsoFinsetE01Atom a = a.val.toFinset.image DCFMinterm.equivE01Atom := by
  simp [orderIsoFinsetE01Atom]

/-- Every order automorphism of `ContextCMM 0 1` ($\mathbf{E}\llbracket 0, 1 \rrbracket$) is
induced by a prime uniform replacement $\varrho \in \mathcal{R}_p(1)$. -/
theorem primeUROrderIso_zero_one_surjective :
    Function.Surjective (primeUROrderIso 0 1) := by
  intro f
  let g : Finset E01Atom ≃o Finset E01Atom :=
    (orderIsoFinsetE01Atom.symm.trans f).trans orderIsoFinsetE01Atom
  have hatom : ∀ A : E01Atom, ∃ B : E01Atom, g {A} = {B} := fun A ↦
    isAtom_finset_e01Atom_iff.mp ((g.isAtom_iff {A}).mpr (isAtom_finset_e01Atom_iff.mpr ⟨A, rfl⟩))
  have hatomSymm : ∀ B : E01Atom, ∃ A : E01Atom, g.symm {B} = {A} := fun B ↦
    isAtom_finset_e01Atom_iff.mp
      ((g.symm.isAtom_iff {B}).mpr (isAtom_finset_e01Atom_iff.mpr ⟨B, rfl⟩))
  let π : E01Atom → E01Atom := fun A ↦ Classical.choose (hatom A)
  let π' : E01Atom → E01Atom := fun B ↦ Classical.choose (hatomSymm B)
  have hπ : ∀ A, g {A} = {π A} := fun A ↦ Classical.choose_spec (hatom A)
  have hπ' : ∀ B, g.symm {B} = {π' B} := fun B ↦ Classical.choose_spec (hatomSymm B)
  let σ : Equiv.Perm E01Atom :=
    { toFun := π
      invFun := π'
      left_inv := fun A ↦
        Finset.singleton_injective (by rw [← hπ', ← hπ, OrderIso.symm_apply_apply])
      right_inv := fun B ↦
        Finset.singleton_injective (by rw [← hπ, ← hπ', OrderIso.apply_symm_apply]) }
  have hg : ∀ s : Finset E01Atom, g s = s.image σ := fun s ↦ by
    ext B; rw [Finset.mem_image]
    refine ⟨fun hB ↦ ⟨σ.symm B, ?_, σ.apply_symm_apply B⟩, ?_⟩
    · exact Finset.singleton_subset_iff.mp
        (hπ' B ▸ (g.symm_apply_le).mpr (Finset.singleton_subset_iff.mpr hB))
    · rintro ⟨A, hA, rfl⟩
      exact Finset.singleton_subset_iff.mp
        (hπ A ▸ g.monotone (Finset.singleton_subset_iff.mpr hA))
  let ϱ : PrimeUR := PrimeUR.mulEquivPermE01Atom.symm σ⁻¹
  refine ⟨ϱ, DFunLike.ext _ _ fun a ↦ orderIsoFinsetE01Atom.injective ?_⟩
  have hfg : orderIsoFinsetE01Atom (f a) = g (orderIsoFinsetE01Atom a) := by simp [g]
  rw [hfg, hg, orderIsoFinsetE01Atom_apply, orderIsoFinsetE01Atom_apply, val_primeUROrderIso_apply,
    ModalContextE.toFinset_applyUR_primeUR, Finset.image_image, Finset.image_image]
  refine Finset.image_congr fun μ _ ↦ ?_
  simp [ϱ]

/-- Bijectivity of `ContextCMM.primeUROrderIso 0 1 : PrimeUR → (ContextCMM 0 1 ≃o ContextCMM 0 1)`:
the $24$ prime uniform replacements realize the entire automorphism group of the $16$-element CMM
lattice $\mathbf{E}\llbracket 0, 1 \rrbracket$. -/
theorem primeUROrderIso_zero_one_bijective :
    Function.Bijective (primeUROrderIso 0 1) :=
  ⟨primeUROrderIso_succ_injective 0 0, primeUROrderIso_zero_one_surjective⟩

/-- Equivalence between `PrimeUR` and the order automorphism group
`ContextCMM 0 1 ≃o ContextCMM 0 1`. -/
noncomputable def equivOrderIsoZeroOne : PrimeUR ≃ (ContextCMM 0 1 ≃o ContextCMM 0 1) :=
  Equiv.ofBijective (primeUROrderIso 0 1) primeUROrderIso_zero_one_bijective
@[simp] theorem equivOrderIsoZeroOne_apply (ϱ : PrimeUR) :
    equivOrderIsoZeroOne ϱ = primeUROrderIso 0 1 ϱ := by rfl

/-- Finite enumeration instance on the automorphism group `ContextCMM 0 1 ≃o ContextCMM 0 1`. -/
noncomputable instance instFintypeOrderIsoZeroOne :
    Fintype (ContextCMM 0 1 ≃o ContextCMM 0 1) :=
  Fintype.ofEquiv PrimeUR equivOrderIsoZeroOne

private def invPrimeUROrderIsoHom : PrimeUR →* (ContextCMM 0 1 ≃o ContextCMM 0 1) where
  toFun ϱ := primeUROrderIso 0 1 ϱ⁻¹
  map_one' := by rw [inv_one, primeUROrderIso_one]
  map_mul' ϱ₁ ϱ₂ := by rw [mul_inv_rev, primeUROrderIso_mul]

/-- Group isomorphism between `ContextCMM 0 1 ≃o ContextCMM 0 1` and `Equiv.Perm (Fin 4)`
($\mathrm{S}_4$). -/
noncomputable def orderIsoZeroOneMulEquivPermFin4 :
    (ContextCMM 0 1 ≃o ContextCMM 0 1) ≃* Equiv.Perm (Fin 4) :=
  (MulEquiv.ofBijective invPrimeUROrderIsoHom
    (primeUROrderIso_zero_one_bijective.comp inv_bijective)).symm.trans PrimeUR.mulEquivPermFin4

end ContextCMM

/-- The CMM lattice $\mathbf{E}\llbracket 0, 1 \rrbracket$ admits precisely $24$ order
automorphisms. -/
theorem card_contextCMM_zero_one_orderIso :
    Fintype.card (ContextCMM 0 1 ≃o ContextCMM 0 1) = 24 := by
  rw [Fintype.card_congr ContextCMM.equivOrderIsoZeroOne.symm, PrimeUR.card_primeUR]

end CMMLatticeAutomorphisms

/-! ### Context CMM Families $\mathcal{C}(\mathbf{S})$ and Unique Determination of Logics -/

section ContextCMMFamilies

/-- Indexed family $\mathcal{C}(\mathbf{S}) = ({}_v^d\llbracket \mathbf{S} \rrbracket)_{v, d \in
\mathbb{N}}$ of Characteristic Minmatrices of a classical modal logic
`S : ClassicalModalLogic ℕ` across all bounded modal contexts $(v, d)$. -/
noncomputable def cmmFamily (S : ClassicalModalLogic ℕ) (v d : ℕ) : ContextCMM v d :=
  ⟨cmm v d S, ModalContextE.isCMM_cmm v d S⟩
lemma cmmFamily_def (S : ClassicalModalLogic ℕ) (v d : ℕ) :
    cmmFamily S v d = ⟨cmm v d S, ModalContextE.isCMM_cmm v d S⟩ := by rfl
@[simp, grind =] theorem val_cmmFamily (S : ClassicalModalLogic ℕ) (v d : ℕ) :
    (cmmFamily S v d).val = cmm v d S := by rfl

/-- A bounded formula $\varphi \in \mathcal{F}(v, d)$ is a theorem of `S` if and only if its
class in `ModalContextE v d` includes `(cmmFamily S v d).val`. -/
theorem mem_iff_cmmFamily_val_le {v d : ℕ} {S : ClassicalModalLogic ℕ} {φ : ModalFormula ℕ}
    (hφ : InContext v d φ) :
    φ ∈ S ↔ (cmmFamily S v d).val ≤ ModalContextE.ofFormula φ hφ := mem_iff_cmm_le hφ

/-- Every classical modal logic `S : ClassicalModalLogic ℕ` is uniquely determined by its context
CMM family `cmmFamily S`. -/
theorem cmmFamily_injective : Function.Injective cmmFamily :=
  fun _ _ h ↦ ext_cmm fun v d ↦ congrArg Subtype.val (congrFun (congrFun h v) d)

/-- Two classical modal logics over $\mathbb{N}$ coincide if and only if their context CMM
families coincide. -/
@[simp, grind =] theorem cmmFamily_eq_iff {S₁ S₂ : ClassicalModalLogic ℕ} :
    cmmFamily S₁ = cmmFamily S₂ ↔ S₁ = S₂ := cmmFamily_injective.eq_iff

/-- At every context $(v, d)$, `cmmFamily · v d` is antitone with respect to logic inclusion. -/
theorem cmmFamily_antitone (v d : ℕ) : Antitone (fun S ↦ cmmFamily S v d) :=
  fun _ _ h ↦ ContextCMM.val_le_val.mp (cmm_antitone v d h)

/-- Inclusion of classical modal logics over $\mathbb{N}$ is reversed pointwise across all
context CMMs: $S_1 \le S_2 \iff \forall v, d,\, \mathcal{C}(S_2)(v, d) \le
\mathcal{C}(S_1)(v, d)$. -/
theorem le_iff_forall_cmmFamily_le {S₁ S₂ : ClassicalModalLogic ℕ} :
    S₁ ≤ S₂ ↔ ∀ v d : ℕ, cmmFamily S₂ v d ≤ cmmFamily S₁ v d := by
  refine ⟨fun h v d ↦ cmmFamily_antitone v d h, fun h φ hφ ↦ ?_⟩
  obtain ⟨v, d, hctx⟩ := exists_inContext φ
  exact (mem_iff_cmmFamily_val_le hctx).mpr
    ((ContextCMM.val_le_val.mpr (h v d)).trans ((mem_iff_cmmFamily_val_le hctx).mp hφ))

/-- Minimal classical modal logic $\mathbf{E}$ (`⊥`) has top CMM `⊤` in every context $(v, d)$. -/
@[simp] theorem cmmFamily_bot (v d : ℕ) : cmmFamily ⊥ v d = ⊤ := ContextCMM.ext (cmm_bot v d)
/-- Inconsistent modal logic $\mathbf{F}$ (`⊤`) has bottom CMM `⊥` in every context $(v, d)$. -/
@[simp] theorem cmmFamily_top (v d : ℕ) : cmmFamily ⊤ v d = ⊥ := ContextCMM.ext (cmm_top v d)

/-- Non-collapse promotion compatibility criterion between degrees $d$ and $d + 1$: for any
$x \in \mathbf{E}[v, d]$, the degree-$(d + 1)$ CMM `cmm v (d + 1) S` is included in `x.promote`
if and only if `cmm v d S ≤ x`. -/
theorem cmm_succ_le_promote_iff {v d : ℕ} {S : ClassicalModalLogic ℕ} {x : ModalContextE v d} :
    cmm v (d + 1) S ≤ x.promote ↔ cmm v d S ≤ x := by
  rw [← rep_mem_iff_cmm_le, ← rep_mem_iff_cmm_le]
  have hprom : x.promote =
      ModalContextE.ofFormula x.rep (x.rep_inContext.mono le_rfl (Nat.le_succ d)) := by
    rw [← ModalContextE.promote_ofFormula x.rep x.rep_inContext, ModalContextE.ofFormula_rep]
  rw [hprom, ← ModalContextE.mem_logic_iff_rep_mem S
    (x.rep_inContext.mono le_rfl (Nat.le_succ d))]

/-- Promotion compatibility of context CMM families: for every logic `S` and context $(v, d)$,
`(cmmFamily S v (d + 1)).val ≤ (cmmFamily S v d).val.promote`. -/
theorem cmmFamily_val_succ_le_promote (S : ClassicalModalLogic ℕ) (v d : ℕ) :
    (cmmFamily S v (d + 1)).val ≤ (cmmFamily S v d).val.promote :=
  cmm_succ_le_promote v d S

/-- Two-sided promotion compatibility for `cmmFamily`: `(cmmFamily S v (d + 1)).val ≤ x.promote`
iff `(cmmFamily S v d).val ≤ x`, ensuring both inclusion under `(cmmFamily S v d).val.promote`
and non-collapse of `cmmFamily S v d` by `cmmFamily S v (d + 1)`. -/
theorem cmmFamily_val_succ_le_promote_iff {v d : ℕ} {S : ClassicalModalLogic ℕ}
    {x : ModalContextE v d} :
    (cmmFamily S v (d + 1)).val ≤ x.promote ↔ (cmmFamily S v d).val ≤ x :=
  cmm_succ_le_promote_iff

/-- The context-$(v, d)$ CMM of the meet $S_1 \sqcap S_2$ ($\mathbf{S}_1 \odot \mathbf{S}_2$)
equals the join `cmmFamily S₁ v d ⊔ cmmFamily S₂ v d` in `ContextCMM v d`. -/
@[simp] theorem cmmFamily_inf (S₁ S₂ : ClassicalModalLogic ℕ) (v d : ℕ) :
    cmmFamily (S₁ ⊓ S₂) v d = cmmFamily S₁ v d ⊔ cmmFamily S₂ v d :=
  ContextCMM.ext (cmm_inf v d S₁ S₂)

/-- Underlying `ModalContextE v d` join identity for `cmmFamily (S₁ ⊓ S₂) v d`. -/
theorem val_cmmFamily_inf (S₁ S₂ : ClassicalModalLogic ℕ) (v d : ℕ) :
    (cmmFamily (S₁ ⊓ S₂) v d).val = (cmmFamily S₁ v d).val ⊔ (cmmFamily S₂ v d).val :=
  cmm_inf v d S₁ S₂

/-- At every context $(v, d)$, the CMM of the join $S_1 \sqcup S_2$ ($\mathbf{S}_1 \oplus
\mathbf{S}_2$) is bounded above by the CMM-lattice meet `cmmFamily S₁ v d ⊓ cmmFamily S₂ v d`. -/
theorem cmmFamily_sup_le (S₁ S₂ : ClassicalModalLogic ℕ) (v d : ℕ) :
    cmmFamily (S₁ ⊔ S₂) v d ≤ cmmFamily S₁ v d ⊓ cmmFamily S₂ v d :=
  le_inf (cmmFamily_antitone v d le_sup_left) (cmmFamily_antitone v d le_sup_right)

/-- Equivariance of context CMM families under prime uniform replacements:
$\mathcal{C}(\mathbf{S}_\varrho)(v, d) = f_\varrho(\mathcal{C}(\mathbf{S})(v, d))$, i.e.,
$\mathcal{C}(\mathbf{S}_\varrho) = \mathcal{C}_\varrho(\mathbf{S})$. -/
@[simp, grind =] theorem cmmFamily_mapLogic (ϱ : PrimeUR) (S : ClassicalModalLogic ℕ) (v d : ℕ) :
    cmmFamily (ϱ.mapLogic S) v d = ContextCMM.primeUROrderIso v d ϱ (cmmFamily S v d) :=
  ContextCMM.ext (cmm_mapLogic v d ϱ S)

end ContextCMMFamilies

end Papers.arxiv_2103_12709

end
