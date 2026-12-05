# Lévy's modulus of continuity theorem

Let B be a standard Wiener process (Mathlib's `IsBrownianReal`: a centred Gaussian process with covariance min(s, t) and almost surely continuous paths) on a probability space. Then, almost surely, lim_{h → 0⁺} sup_{t, t′ ∈ [0,1]; |t − t′| ≤ h} |B_{t′} − B_t| / √(2h log(1/h)) = 1. The limit exists and equals 1, so both limsup ≤ 1 and liminf ≥ 1 are part of the statement.

Mathlib at the pin defines `IsBrownianReal` but does not construct a process satisfying it, so `A.lean` cannot prove that the hypotheses are jointly satisfiable. This is flagged on the issue; the theorem is proved for every process that satisfies them.

**Source:** Wikipedia, "Lévy's modulus of continuity theorem" (Statement of the result); P. Lévy (1954) p. 172; Mörters–Peres, *Brownian Motion*, Thm 1.14; Karatzas–Shreve, Thm 2.9.25.
**Status:** verified, Tier 3; proof in TuriMath/levy-modulus-theorem#3.

## What is checked

`Theorems/LevyModulusTheorem/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other (B is an elementary ε–δ form for a Wiener process). `Equiv.lean` proves they are equivalent (statements PR: TuriMath/levy-modulus-theorem#2). To judge whether the theorem is the right one, read `A.lean`.

## Proof

The proof is of statement B, transferred to A through the equivalence. Upper half: a Chernoff bound and a union bound over dyadic pairs, Borel–Cantelli, then dyadic chaining and a choice of level n with (n+1)³/2^{n+1} < h ≤ n³/2^n (`Tail.lean`, `Upper.lean`, `Chain.lean`, `UpperDet.lean`). Lower half: independence of increments on the grid k/m, a Gaussian lower-tail bound for an interval, Borel–Cantelli, then comparison across h ∈ (1/(m+1), 1/m] (`Lower.lean`). Mathlib has no Gaussian lower tail and no Brownian modulus result, so these are proved here. All exponents go through exp and log, with no real powers.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
