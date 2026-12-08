# Prime sums of prescribed degrees in residue classes

Ruiyi Zhang

DOI: [10.5281/zenodo.24946179](https://doi.org/10.5281/zenodo.24946179)  
Lean (Palomar): [PALOMAR-2026-12-08-000020](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-08-000020), verified at commit
[`09462218802639a6a8bcb5cbbfec707f709f95c8`](https://github.com/ryzfsu/polynomial-prime-sums-prescribed-degrees/tree/09462218802639a6a8bcb5cbbfec707f709f95c8) of the `palomar` branch
(its Lean files are identical to [`lean/`](lean/) on `main`)

Over the field with three elements, every sufficiently wide polynomial residue class contains a sum of two monic primes of prescribed distinct degrees. The proof bounds the unit classes missed by primes in each degree and counts pairs of units with a prescribed sum. The theorem has been checked in Lean 4.

**Background.** Effinger and Hayes treat additive problems over polynomial rings. For the degrees n-1 and n, Bender and Pollack (arXiv:0912.1702, Theorem 1.1) count representations of individual monic targets when the odd field size grows. Pollack (IJNT 2011, Theorems 1.1-1.2) bounds the exceptional set for sums of two primes of the same degree with fixed nonzero scalars. This work fixes the field with three elements, allows any prescribed degrees m < n, and finds a representation in every residue class modulo M under the explicit width condition. The character-sum input is the known square-root bound for Hayes characters (Weil, as observed by Rhin), used here in the form proved elementarily in the companion paper (doi:10.5281/zenodo.24936052).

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

## Lean

The Palomar registry entry [PALOMAR-2026-12-08-000020](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-08-000020) registers commit 09462218802639a6a8bcb5cbbfec707f709f95c8 of the `palomar` branch.

The [Lean package](lean/) includes the challenge statement, solution and build instructions. Theorem 1.1 is `PrescribedPrimeSums.prime_sums_in_residue_class`. Its axioms are `propext`, `Classical.choice` and `Quot.sound`.

The package includes the formalized character bound from R. Zhang, *An elementary proof of a square-root bound for Hayes characters*, preprint (2026), [doi:10.5281/zenodo.24936052](https://doi.org/10.5281/zenodo.24936052).

## Citation

Ruiyi Zhang, *Prime sums of prescribed degrees in residue classes*, 2026. Preprint, Zenodo. https://doi.org/10.5281/zenodo.24946179

```bibtex
@misc{zhang2026prescribed,
  author = {Zhang, Ruiyi},
  title = {Prime sums of prescribed degrees in residue classes},
  year = {2026},
  publisher = {Zenodo},
  note = {Preprint},
  doi = {10.5281/zenodo.24946179},
  url = {https://doi.org/10.5281/zenodo.24946179}
}
```

## License

The paper is licensed under [CC BY 4.0](LICENSES/CC-BY-4.0.txt). The Lean code is licensed under [Apache-2.0](LICENSES/Apache-2.0.txt).
