# Hyperfiniteness of Borel actions of countable metabelian groups

This Lean project formalizes Theorem 1.1. Every Borel action of a countable metabelian group on a standard Borel space has a hyperfinite orbit equivalence relation.

The theorem is `MetabelianHyperfinite.metabelianOrbit_hyperfinite` in [MetabelianHyperfinite.lean](MetabelianHyperfinite.lean). Its metabelian hypothesis says that the commutator subgroup is abelian. The action hypothesis requires that each group element acts by a measurable map.

## Build

The project uses Lean `v4.33.1` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
lake exe cache get
lake build
```

The [Lean workflow](.github/workflows/lean.yml) runs the build on pushes and pull requests.

## Proof

The proof constructs a two-scale Borel cover from horizontal cuts and finite colorings on quotient charts. Recursive merging produces two pointwise exhaustions. Tail intersections and a first-return map give an increasing sequence of finite Borel equivalence relations whose union is the orbit relation.

The `HirschProof` modules and their supporting definitions reuse Lean code from the accompanying formalization of *Hyperfiniteness and finite Hirsch length*. The source is licensed under [Apache 2.0](LICENSE).
