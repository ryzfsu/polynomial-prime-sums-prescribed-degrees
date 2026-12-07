# Prime sums of prescribed degrees in residue classes

Repository: <https://github.com/ryzfsu/polynomial-prime-sums-prescribed-degrees>

Ruiyi Zhang

## Main theorem

Let $`M`$ and $`A`$ be arbitrary polynomials over the field with three elements,
and let $`m,n`$ be natural numbers. Suppose $`M`$ is monic, $`1 \le m < n`$, and

```math
16 \cdot 2^r m^2 \le 3^{\max(m-\deg M,0)},
```

where $`r`$ is the number of distinct monic irreducible factors of $`M`$.
Then there exist monic irreducible polynomials $`P,Q`$ of degrees $`m,n`$,
respectively, such that $`M \mid P+Q-A`$. This includes $`M=1`$, with $`r=0`$.

The Lean declaration is `PrescribedPrimeSums.prime_sums_in_residue_class : PrescribedPrimeSums.ResidueClasses.PrescribedDegreePrimeSum`.
`Challenge.lean` states the theorem independently using Mathlib.
`Solution.lean` imports the proof, including the companion Weil–Hayes moment bound.

## Build

```sh
lake -R -Kstrict=true build Solution SolutionAxioms
lake build Challenge
lake env leanchecker Solution
lake comparator
```
