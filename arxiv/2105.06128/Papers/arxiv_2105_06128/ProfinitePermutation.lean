module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Ardakov, Peter Schneider, "The
   Bernstein center in natural characteristic", arXiv:2105.06128,
   https://arxiv.org/abs/2105.06128. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_06128.ProfinitePermutation.ClosedDelta
public import Papers.arxiv_2105_06128.ProfinitePermutation.Module
public import Papers.arxiv_2105_06128.ProfinitePermutation.OrbitInvariants
public import Papers.arxiv_2105_06128.ProfinitePermutation.Partitions

/-!
# Fixed Points in Profinite Permutation Modules

Formalization of Section 5 of Ardakov and Schneider, *The Bernstein center in natural
characteristic* (`arXiv:2105.06128`), proved in Lean with standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2105.06128».clopenStabilizerOpen`: open stabilizer of a clopen subset.
* `Papers.«arxiv-2105.06128».StableOpenPartition`: finite `Γ`-stable clopen partitions.
* `Papers.«arxiv-2105.06128».profiniteSetEquivLimitStableOpenPartition`: homeomorphism with the
  projective limit of finite `Γ`-stable clopen partitions.
* `Papers.«arxiv-2105.06128».PermModule`, `Papers.«arxiv-2105.06128».PermModuleInvariants`:
  profinite permutation `R[Γ]`-module `R[[Y]]` and fixed submodule `R[[Y]]^Γ`.
* `Papers.«arxiv-2105.06128».isClosedEmbedding_permModuleMap`: closed pushforward embedding for
  `Γ`-equivariant closed embeddings.
* `Papers.«arxiv-2105.06128».orbitSumMap`, `Papers.«arxiv-2105.06128».denseRange_orbitSumMap`:
  density of orbit sums in `R[[Y]]^Γ` for pro-`p` actions in characteristic `p`.
* `Papers.«arxiv-2105.06128».permModuleInvariantsEquivOfIsClosed`: topological `R`-linear
  isomorphism `R[[Δ_Γ(Y)]]^Γ ≃L[R] R[[Y]]^Γ` when `Δ_Γ(Y)` is closed.
* `Papers.«arxiv-2105.06128».isOpen_finiteOrbitPoints_nonClosedExample`,
  `Papers.«arxiv-2105.06128».not_isClosed_finiteOrbitPoints_nonClosedExample`: `ℤ_[p]`-example
  where `Δ_Γ(Y)` is open and not closed.

## Source correspondence

* `OpenStab`: `clopenStabilizer`, `isOpen_clopenStabilizer`, `clopenStabilizerOpen`
* `lem:EqRefsExist`: `exists_stableOpenPartition_refines`
* `lem:EqPtsCofinal`: `profiniteSetEquivLimitStableOpenPartition`
* `R[[Y]]`, `Δ_Γ(Y)`: `PermModule`, `PermModuleInvariants`,
  `finiteOrbitPoints_eq_iUnion_fixedPoints_openSubgroup`,
  `finiteOrbitPoints_eq_iUnion_fixedPoints_openNormalSubgroup`
* `FiniteInvariants`: `finiteOrbitInvariantsEquiv`
* `f:sigmaQR`, `f:GenInv`: `sigmaQR`, `OrbitPermLimit`, `invariantsLimitEquiv`
* `lem:currents`: `mem_orbitLimit_iff`
* `FixedPoint`: `denseRange_orbitLimitDiscreteMap`, `denseRange_orbitSumMap`
* `cor:OrbitSumsGen`: `orbitLimitEquivInvariantsOfIsClosed`,
  `permModuleInvariantsEquivOfIsClosed`, `permModuleTrivialEquiv`
* End-of-section example: `NonClosedExampleSpace`,
  `isOpen_finiteOrbitPoints_nonClosedExample`, `not_isClosed_finiteOrbitPoints_nonClosedExample`

## Formalization notes

* Corollary `cor:OrbitSumsGen` (`arXiv:2105.06128`, Section 5): the source writes
  `j : R[[\Gamma \backslash \Delta_\Gamma(Y)]] \to R[[\Delta_\Gamma(Y)]]^\Gamma` and
  states that `j` has closed image by functoriality of `Z \mapsto R[[Z]]`. If `R[[\Gamma
  \backslash \Delta_\Gamma(Y)]]` denotes the unweighted profinite permutation module of the
  orbit space `\Gamma \backslash \Delta_\Gamma(Y)`, no continuous map `j` extends
  `\upsilon`: for `Y = OnePoint (\mathbb{N} \times \mathbb{Z}/p\mathbb{Z})`,
  `\Gamma = \mathbb{Z}/p\mathbb{Z}`, and `R = \mathbb{Z}/p\mathbb{Z}`,
  `\Delta_\Gamma(Y) = Y` is closed and `[n] \to [\infty]` in the unweighted quotient module
  while `\upsilon([n]) \to 0 \neq \upsilon([\infty])` in `R[[Y]]^\Gamma`
  (`corOrbitSumsGen_unweighted_counterexample`). The weighted projective limit
  `OrbitPermLimit R Γ (finiteOrbitSet Γ Y)` from `f:GenInv` repairs `j`
  (`orbitLimitEquivInvariantsOfIsClosed`); both agree when `Γ` acts trivially on `Δ_Γ(Y)`
  (`permModuleTrivialEquiv`).
-/
