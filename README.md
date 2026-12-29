# Computing the meet of worker-quasi-stable matchings

[Zenodo DOI](https://doi.org/10.5281/zenodo.25745547)

**Independent preprint · 2026-12-29** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex)

[Bonifacio et al., §6, author version p. 20](https://arxiv.org/pdf/2103.16330v4#page=20). Another proof of the known finite lattice meet theorem and a direct answer to the computational question. For any two worker-quasi-stable matchings, delete rejected offers under both firm Blair ceilings in at most as many strict rounds as contracts. Unlike [Yang, Theorem 2](https://arxiv.org/pdf/2305.17948v11#page=9), this does not list common lower bounds. No priority claim.

[Bonifacio 等，§6 作者稿第20页](https://arxiv.org/pdf/2103.16330v4#page=20)。已知有限格中交存在性的另一证明，并直接回答如何计算。任取两个工人准稳定匹配，在两个企业 Blair 上界下逐轮删去被拒邀约，严格更新次数不超过合同数。区别于 [Yang 定理2](https://arxiv.org/pdf/2305.17948v11#page=9)，无须先列全部共同下界。不主张首解。

## Verification

Lean 4.36.0 and Mathlib 4.36.0, one portable module, eight standard-axiom checks. The edge-level blocking-pair statement, all-submenus equivalence, finite deletion theorem and arbitrary-family existence are checked. Aggregation from individual firms, oracle accounting, asynchronous schedules, transfinite iteration and the exact ordinal examples are on paper. Independent finite regression passed.

[Lean source](Key.lean) · [Reproduction log](VERIFICATION.txt). The manuscript is not an end-to-end Lean proof. This AI-assisted preprint has not been peer reviewed. The venues cited below are sources of the questions, not publication venues for this work. No priority claim is made.

## Problem sources and related work

- [Bonifacio, Guiñazú, Juarez, Neme and Oviedo · Games and Economic Behavior 135 (2022), 188–200](https://doi.org/10.1016/j.geb.2022.06.004)
- [Original unnumbered meet question · author version §6 p. 20; model and Theorem 1 pp. 4–5](https://arxiv.org/pdf/2103.16330v4#page=20)
- [Bonifacio, Juarez and Manasero · many-to-many extension, §5 p. 15](https://arxiv.org/pdf/2407.21198v4#page=15)
- [Yang · Reachable Stability Lattices after Population Shocks, Theorem 2, pp. 8–9](https://arxiv.org/pdf/2305.17948v11#page=9)
- [Danilov and Shamkanov · A short way to stability, Lemma 1 and §6](https://arxiv.org/pdf/2511.16104#page=4)

## Reproduce

Use the pinned Lean toolchain via elan, Python 3.10+ for any finite tests, and Tectonic for the PDF.

```sh
lake update
lake exe cache get
sh verify.sh
tectonic --untrusted paper/main.tex
```

## Citation and rights

See [citation metadata](CITATION.cff) and the [license](LICENSE). Copyright © 2026 Yuanhongde Wang. All rights reserved.
