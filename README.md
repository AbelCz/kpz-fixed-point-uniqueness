# KPZ fixed-point uniqueness: two Lean-checked counterexamples

**Ábel Czupor · 28 November 2026** · Top 500 problem #449

The uniqueness assertion in [Remark 4.12 of Matetski–Quastel–Remenik (2021)](https://doi.org/10.4310/ACTA.2021.v227.n1.a3) does not hold under the conditions it lists. Two Hopf–Lax evolutions obey the named scaling, translation, skew-reversibility, and locality conditions, but give heights **1/4** and **1/8** at time 1 and position 0 from the same initial profile (f(x)=x). Their laws therefore differ.

This result concerns the **original 2021 statement as written**. It does not address [the stronger normalized 2026 formulation](https://doi.org/10.1137/25M1805643) or KPZ universality. Independent specialist review and priority confirmation are pending.

[Is It Solved problem page](https://isitsolved.com/open/IIS-O-1373) · [Submitted disproof for review](https://isitsolved.com/claims/1908)

## Read and verify

- [Paper (PDF)](kpz-449-paper.pdf)
- [Reproducible source ZIP](kpz-449-source.zip)
- [Lean source](KPZ449.lean) · [Build and axiom audit](BUILD-VERIFICATION.txt)
- [Personal research page](https://czupor.me/research/problem-449/)

The main theorem is `KPZ449.published_remark_4_12_disproved`. The project uses pinned Lean and Mathlib 4.19.0. From this repository's root:

```sh
bash verify.sh
```

The recorded clean rebuild and trust-level-zero audit report only `propext`, `Classical.choice`, and `Quot.sound`. The argument uses the classical Hopf–Lax formula. The manuscript acknowledges OpenAI Codex assistance.
