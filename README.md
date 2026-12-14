# Four powerful-number questions of Erdős

For each of $2^n+1$, $2^n-1$, $n!+1$ and $n!-1$, only finitely many natural
indices $n$ give a powerful number. Equivalently, every sufficiently late term
has a prime divisor of multiplicity one.

These are the four variants of [Erdős problem 936](https://www.erdosproblems.com/936)
in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/7b465cb0ddde5a4b2c23aad4f2c545ce8600ae14/FormalConjectures/ErdosProblems/936.lean).
We use the [same definition of powerful](https://github.com/google-deepmind/formal-conjectures/blob/7b465cb0ddde5a4b2c23aad4f2c545ce8600ae14/FormalConjecturesForMathlib/Data/Nat/Full.lean).
It includes 0 and 1. The proof gives no explicit threshold or list of exceptions.

## Argument

Write $R(x)$ for the product of the distinct prime divisors of $x$.
Let $x>1$, $y=x\pm1$ and $c=\max(x,y)$. The integer form of abc with
exponent $4/3$ gives a constant $K$ independent of $x$ and the sign such that

$$c^3\le K R(x)^4 R(y)^4.$$

Indeed, the two neighbors are coprime and the third term of the abc triple
is 1. If $y$ is powerful then $R(y)^2\mid y$, so $R(y)^4\le c^2$.
Cancellation gives $x\le c\le K R(x)^4$.

For $x=2^n$ and $n>0$ this forces $2^n\le16K$. For $x=n!$ the radical is
the primorial through $n$, at most $4^n$, so $n!\le K\,256^n$.
Both inequalities fail for all sufficiently large $n$.

## Prior work

[Cushing and Pascoe, Theorem 4.1](https://arxiv.org/abs/1611.01192)
deduced the factorial cases from abc for arbitrary fixed distances.
[CrowdMath, Theorem 2.3](https://arxiv.org/abs/2005.07321) treats positive
shifts of powers under abc, including $2^n+1$.

Steven Kearney released [Lean 4.34.1 proofs of all four statements](https://github.com/steven-khimba/open-math-agents/releases/tag/erdos936-v1.0.0)
on December 12, 2026, and reported them in [Formal Conjectures issue 10391](https://github.com/google-deepmind/formal-conjectures/issues/10391).
His release uses the finite-list form of abc and credits earlier Left to Solve work.

This independent Lean 4.36 formalization treats both signs and both families together. It uses
the integer abc bound in [legendre-conjecture](https://github.com/hieu-lee/legendre-conjecture/tree/1680a3e1309e6916de330abef9c2d8221d79ec18)
and [Mark Vladimir Prizmic's Lean 4.36 port](https://github.com/markprizmic1-source/openai-math-lean436/tree/0a39fb52b8a2f36603dd3e776b2a05e86658d0e1)
of [OpenAI's abc proof](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean).
The four theorems have no abc premise. We make no priority claim.

## Verification

Use Lean and Mathlib v4.36.0 with the committed Lake manifest.

```sh
lake exe cache get
lake build Challenge
lake --wfail build Solution
```

[Challenge.lean](Challenge.lean) contains the four intentional statement
placeholders for Comparator. It imports only Mathlib. [Solution.lean](Solution.lean)
proves the same statements independently of Challenge.
[comparator.json](comparator.json) permits only `propext`, `Classical.choice`
and `Quot.sound`. The Palomar workflow checks the pinned snapshot.

## Credits

Hieu Le ([@hieu-lee](https://github.com/hieu-lee)) directed the project and
maintains the proof. OpenAI Codex generated the argument, Lean proof and
submission files. [formalization.yaml](formalization.yaml) records the sources
and review scope. There is no claim of human peer review.

The project is distributed under [Apache-2.0](LICENSE). It adapts the definitions
and theorem statements of the Formal Conjectures authors under the same license.
