# phosphene/exact: Living Without Elements

> *"Since a category consists of arrows, our subject could also be described as learning how to live without elements, using arrows instead."*
> — Saunders Mac Lane, *Categories for the Working Mathematician* (1971, Preface p. vii)

A pure, standalone formalization of **Exact and Abelian Categories** in **Lean 4.36.0**, built under the **Phosphene Discrete Form Theory (DFT)** quality standard.

## Mathematical Scope & Pedigree
- **Saunders Mac Lane (1971):** *Categories for the Working Mathematician*, Chapter VIII ("Abelian Categories", pp. 190–210).
- **David A. Buchsbaum (1955):** *Exact categories and duality*, Trans. Amer. Math. Soc. 80.
- **Alexander Grothendieck (1957):** *Sur quelques points d'algèbre homologique*, Tôhoku Math. J. 9.

## Architecture
- `Exact.Category`: Decomposed categorical primitives (`Quiver`, `HasId`, `HasComp`, `IsAssociative`, `IsUnital`, `Category`, `Iso`, `IsMono`, `IsEpi`).
- `Exact.Zero`: Initial/terminal objects, null objects (`IsZeroObject`), and zero morphisms `0 : A ⟶ B`.
- `Exact.Kernel`: Equalizers with zero (`IsKernel`), coequalizers with zero (`IsCokernel`), normal monics/epis, and proofs that kernels are monic and cokernels are epic.
- `Exact.Biproduct`: Binary biproducts (`Biproduct A B`, direct sums `A ⊕ B`).
- `Exact.Abelian`: The Buchsbaum–Grothendieck–Mac Lane axioms (`IsAbelian`), and the fundamental theorem that any monic and epic morphism is an isomorphism (`iso_of_mono_epi`).
- `Exact.Sequence`: Complexes (`IsComplex`) and short exact sequences (`ShortExactSequence`).

## Quality Gates
1. **Gate 1 (Hygiene):** Typed source audit, valid UTF-8, zero stray control chars, zero `sorry`/`admit` stubs.
2. **Gate 2 (Compilation):** Lake 5.0 compilation under `-DwarningAsError=true`.
3. **Gate 3 (Reflection):** Compile-time `#guard` checks.
4. **Gate 4 (Soundness):** Metaprogramming environment audit over all `.olean` declarations—strictly foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).
