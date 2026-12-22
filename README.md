# The geometry of random minimal factorizations of a long cycle via biconditioned bitype random trees

[![CI](https://github.com/igor-kortchemski/minimal-factorizations-long-cycle/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/igor-kortchemski/minimal-factorizations-long-cycle/actions/workflows/lean_action_ci.yml?query=branch%3Amain)

This is a Lean 4 and Mathlib formalization of *The geometry of random minimal factorizations of a
long cycle via biconditioned bitype random trees* by Valentin Féray and Igor Kortchemski, *Annales
Henri Lebesgue* 1 (2018), 149–226, [doi:10.5802/ahl.5](https://doi.org/10.5802/ahl.5)
([arXiv:1712.06542v2](https://arxiv.org/abs/1712.06542v2)), and of the authors'
[corrigendum](https://igor-kortchemski.perso.math.cnrs.fr/articles/corrigendum.pdf) of 28 June 2021.
**All 40 numbered theorems, propositions, lemmas and corollaries of the paper are stated in Lean and
proved, together with six companion statements. Nine corrections to the paper and its corrigendum
are recorded ([below](#main-results)). No result cited by the paper is assumed. The proofs use only
the axioms `propext`, `Classical.choice` and `Quot.sound`, with no `sorry` outside the Challenges.**
Links: [statements](Challenge.lean) · [correspondence record](FORMALIZATION_REPORT.md) · [verification](#verify).

<!-- BEGIN VERIFICATION STATUS -->
**Verification status.** Local checks, December 2026. For each of the two entries
([comparator.json](comparator.json) and [excursion/comparator.json](excursion/comparator.json)), a
local version of the check of Lean's Comparator passed: the Challenge and the Solution agree on every
compared declaration and on every constant it reaches, they use only the permitted axioms, and the
Solution replays in the kernel checkers `leanchecker` and NanoDa. The strict build (`--wfail`) of the
library and of both Solutions passed. On 21 December 2026, the [CI](https://github.com/igor-kortchemski/minimal-factorizations-long-cycle/actions/runs/50783096811) and the full mechanical preflight of [Palomar](https://github.com/PalomarRegistry), run by the maintainer, passed on commit `fd91485` for both entries ([Theorem 1.3 and Corollary 4.14](https://github.com/igor-kortchemski/minimal-factorizations-long-cycle/actions/runs/50787681135), [Theorem 3.6](https://github.com/igor-kortchemski/minimal-factorizations-long-cycle/actions/runs/50787686355)); the only warning is that the Challenges exceed the preferred review size. Later commits change documentation only. This preflight is the submitter's check, distinct from Palomar's own verification of a submitted commit.
<!-- END VERIFICATION STATUS -->

## Main results

Let $(\tau_1,\dots,\tau_{n-1})$ be a uniform minimal factorization of the cycle $(1\,2\,\cdots\,n)$
into transpositions, with $j$ placed at $e^{-2\pi\mathrm i j/n}$, and $1\le K_n\le n-1$ for $n\ge2$.
Let $F_n$ be the union of the chords of $\tau_1,\dots,\tau_{K_n}$, and $P_n$ the compact set drawn by
the noncrossing partition of the cycles of $\tau_1\cdots\tau_{K_n}$. Theorem 1.3 describes
convergence in law for the Hausdorff distance. If $K_n\to\infty$ and $K_n/\sqrt n\to0$, then
$(F_n,P_n)$ converges jointly to $(\mathbf L_0,\mathbf L_0)$, where $\mathbf L_0$ is the unit circle.
If $K_n/\sqrt n\to c\in(0,\infty)$, the joint limit is $(\mathbf L_c,\mathbf L_c)$, where
$\mathbf L_c$ is coded by the excursion $X^{\mathrm{exc}}$ of the Lévy process $X$ with

$$
\mathbb E\big[e^{-\lambda X_t}\big]=\exp\Big(t\,c^2\big(1-\sqrt{1+2\lambda/c}\big)+t\lambda c\Big),\qquad \lambda\ge0
$$

If both $K_n/\sqrt n$ and $(n-K_n)/\sqrt n$ diverge, then $(F_n,P_n)$ converges jointly to
$(\mathbf L_\infty,\mathbf L_\infty)$, where $\mathbf L_\infty$ is the Brownian triangulation
(part (ii)). If $(n-K_n)/\sqrt n\to c\in[0,\infty)$, part (iii) gives the marginal limits
$F_n\to\mathbf L_\infty$ and $P_n\to\mathbf L_c$ in law.

The proof codes $P_n$ by a two-type BGW tree conditioned on its numbers of vertices of each type.
When $K_n/\sqrt n\to c\in(0,\infty)$, its rescaled coding path converges to $X^{\mathrm{exc}}$
(Theorem 3.6). When $K_n/\sqrt n\to\infty$ and $K_n/n\to\gamma\in[0,1)$, Corollary 4.14 gives
a Brownian bridge limit for the rescaled residual path of the walk conditioned on both endpoint
sums. In the same regime, the tree coding path converges to a Brownian excursion under the
normalization of Proposition 4.15.
Names are in the namespace `MinimalFactorizationsLongCycle`, in
[Statements](MinimalFactorizationsLongCycle/Statements).

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem 1.3(i), $c=0$ | [`theorem1_3_i_zero`](MinimalFactorizationsLongCycle/Statements/Main.lean) | if $K_n\to\infty$ and $K_n/\sqrt n\to0$, then $(F_n,P_n)\to(\mathbf L_0,\mathbf L_0)$ in law |
| Theorem 1.3(i), $c>0$ | [`theorem1_3_i_pos`](MinimalFactorizationsLongCycle/Statements/Main.lean) | if $K_n/\sqrt n\to c\in(0,\infty)$, then $(F_n,P_n)\to(\mathbf L_c,\mathbf L_c)$ in law |
| Theorem 1.3(ii) | [`theorem1_3_ii`](MinimalFactorizationsLongCycle/Statements/Main.lean) | if $K_n/\sqrt n\to\infty$ and $(n-K_n)/\sqrt n\to\infty$, then $(F_n,P_n)\to(\mathbf L_\infty,\mathbf L_\infty)$ in law |
| Theorem 1.3(iii) | [`theorem1_3_iii_forest`](MinimalFactorizationsLongCycle/Statements/Main.lean), [`theorem1_3_iii_partition`](MinimalFactorizationsLongCycle/Statements/Main.lean) | if $(n-K_n)/\sqrt n\to c\in[0,\infty)$, then $F_n\to\mathbf L_\infty$ and $P_n\to\mathbf L_c$ in law |
| Theorem 3.6 | [`theorem3_6`](MinimalFactorizationsLongCycle/Statements/Section3Limits.lean) | if $K_n/\sqrt n\to c>0$, then for the tree and for its variant with a shifted root, $c\,\bar B_{\lfloor u(n-K_n)\rfloor}/n$, padded by $0$ for $u\in[-1,0)$, converges in law to $X^{\mathrm{exc}}$ for the $J_1$ topology |
| Corollary 4.14 | [`corollary4_14`](MinimalFactorizationsLongCycle/Statements/Section4Trees.lean) | if $K_n/\sqrt n\to\infty$ and $K_n/n\to\gamma\in[0,1)$, then under the two-sided conditioning $\bar B_{\lfloor u(n-K_n)\rfloor}/D^\circ_n\to X^{\mathrm{br}}+\sqrt{\gamma/(1-\gamma)}\,W^{\mathrm{br}}$, jointly with a clock error that tends to $0$ (corrected) |

The [report](FORMALIZATION_REPORT.md#result-correspondence) lists all 67 theorems: the other 37
numbered results, and six companions (the laws of $X$ and of its bridge exist and are unique, and
measurability facts that make the laws of $X^{\mathrm{exc}}$ and $\mathbf L_c$ well defined).

**Corrections.** The formalization records nine corrections. The corrigendum normalizes the black
walk by $\sigma^\bullet_n\sqrt n$, with which its constant $\sqrt\gamma/(1-\gamma)$ is inconsistent
with its own Lemma 4.12; its five statements are formalized with the scale $\sigma^\bullet_n\sqrt{n-K_n}$,
which makes them true with the coefficient $\sqrt{\gamma/(1-\gamma)}$. Lemma 4.1 holds for the closure
of $L(Z)$, Lemma 4.9 needs $Z\ge0$, and Proposition 4.5 and Lemma 4.7 need a strengthened (H1). The
others are typos and boundary cases. See [Corrections to the paper](FORMALIZATION_REPORT.md#corrections-to-the-paper).

**Compared statements.** Two files restate results with Mathlib alone, including every definition
they use: [Challenge.lean](Challenge.lean) the five parts of Theorem 1.3, Corollary 4.14 and four
companions; [ChallengeExcursion.lean](ChallengeExcursion.lean) Theorem 3.6, three of these companions
and a measurability lemma of the dependency. A local version of the check of Lean's Comparator has
verified that the theorems proved here are exactly these; the other 56 theorems are not restated.
Each Challenge leaves the metric of the Skorokhod space open, determined by the compared theorem
`dist_eq_j1Dist` (it is the $J_1$ distance) and `MetricSpace.ext`. Not formalized: the remarks.

## Where to start

- [Challenge.lean](Challenge.lean), [ChallengeExcursion.lean](ChallengeExcursion.lean): the statements
  with all their definitions, importing only Mathlib (their `sorry`s are deliberate); [Solution.lean](Solution.lean)
  and [SolutionExcursion.lean](SolutionExcursion.lean) export the proved declarations for the comparison.
- [StatementDefs/](MinimalFactorizationsLongCycle/StatementDefs): the definitions;
  [Statements/](MinimalFactorizationsLongCycle/Statements): the 67 theorems, by section;
  [Proofs/](MinimalFactorizationsLongCycle/Proofs): the proofs.

## Verify

The project pins Lean `v4.35.0`, Mathlib `v4.35.0` (commit `56a005855ea17e0b0958f73ec801ae140b0a1679`)
and [random-trees-lean](https://github.com/igor-kortchemski/random-trees-lean) `v1.1.1` (commit
`36f785f75a74ebbe35231a7976e0c8d97f70fdc8`), locked in [lake-manifest.json](lake-manifest.json). Install Lean with the [official guide](https://leanprover-community.github.io/install/project.html):

```bash
git clone https://github.com/igor-kortchemski/minimal-factorizations-long-cycle.git
cd minimal-factorizations-long-cycle
lake exe cache get
lake build --wfail MinimalFactorizationsLongCycle Solution SolutionExcursion
lake build Challenge ChallengeExcursion
```

Do not run `lake update`. To compare a Challenge with its Solution, run
`python3 -I scripts/local_compare.py ../compare-out` from the clone, with `--config excursion/comparator.json`
for the second entry; the output folder must lie outside the clone and be new or empty. It checks
the match of the declarations and of every constant they reach, the permitted axioms, and the replay
of the Solution in `leanchecker` and NanoDa, without the sandbox of `lake comparator`; it is not an
official Palomar report. The [CI workflow](.github/workflows/lean_action_ci.yml) runs the builds
above and checks the axioms of the 67 theorems, but not the comparison.

## How it was made

The formalization was produced with AI coding agents under the direction of Igor Kortchemski, a
coauthor of the paper, using Claude (Anthropic), GPT (OpenAI) and Kimi (Moonshot AI) models, and
Gemini (Google) for reviews. All statements were drafted, audited against the paper by agents of
several model families, and read back blind before the proofs began. The statements of Theorem 1.3,
Theorem 3.6 and Corollary 4.14 were approved provisionally by two independent agent reviewers before the proofs began, while
the author was away; the author ratified them on 20 December 2026, after the proofs were complete,
and they did not change after approval. The kernel checked every proof and independent agents
re-audited the main ones; no human line-by-line review of the proofs is claimed.

## License and citation

The Lean code and documentation are licensed under [Apache-2.0](LICENSE), which does not cover the
paper; the paper is not redistributed here. Author and maintainer: Igor Kortchemski. To cite the
mathematics, cite the paper; to cite this formalization, see [CITATION.cff](CITATION.cff) and give the
commit used. Report problems through the [issue tracker](https://github.com/igor-kortchemski/minimal-factorizations-long-cycle/issues)
or a pull request that keeps the pinned versions and the statements unchanged.
