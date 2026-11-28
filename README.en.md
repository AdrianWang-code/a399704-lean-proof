# A Lean proof of the three minima conjecture for OEIS A399704

[中文](README.md) · [Original OEIS entry](https://oeis.org/A399704)

For every n≥3, choose the least k≥n such that the sum of 1,2,…,n−1,k divides its product. We prove that this tuple simultaneously minimizes the sum, the product, and the product divided by the sum, among all admissible n-tuples of distinct positive integers. This does not claim uniqueness or priority.

The sum comparison reduces to factorial divisibility. A closed arithmetic certificate handles n<80, and a prime-factor argument constructs a canonical candidate no larger than any competing sum for n≥80. A universal product lower bound then gives the other two minima. See the [mathematical proof notes](PAPER-PROOF.md).

## Reproduce

Use [Lean](https://lean-lang.org/install/) 4.26.0 and pinned mathlib commit `2df2f0150c275ad53cb3c90f7c98ec15a56a1a67`. Fetching dependencies and the build cache requires network access.

```sh
cd lean-proof
lake exe cache get
lake build
lake env lean Verify.lean
lake env lean verification/OEISStatement.lean
```

`A399704.sigg_conjecture` is the finite-set formulation, and `A399704.sigg_conjecture_tuple` is the direct tuple formulation. The axiom check reports only Lean's standard axioms, without `sorryAx`. The finite certificate uses kernel `decide`, not native computation in the proof. ChatGPT and 6.2 Astra subagents collaborated on this result. The attached logs record cloud verification, not local reproduction by the user or external peer review.

The code and documentation are provided under [Apache-2.0](LICENSE) to the extent of the rights available to license.

We hope this proof helps future readers reuse the reduction or find a simpler argument.
