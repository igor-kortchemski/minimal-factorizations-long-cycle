# Formalization report

Lean 4 formalization of *The geometry of random minimal factorizations of a long cycle via
biconditioned bitype random trees* by Valentin Féray and Igor Kortchemski, and of the corrigendum by
the authors. Names are in the namespace `MinimalFactorizationsLongCycle`. Notation is that of the
paper.

## Scope and versions

- **Paper formalized:** arXiv:1712.06542v2. The published version, Ann. H. Lebesgue 1 (2018),
  149–226, doi:10.5802/ahl.5, has the same numbering. Corrigendum by the authors, 28 June 2021:
  <https://igor-kortchemski.perso.math.cnrs.fr/articles/corrigendum.pdf>.
- **In scope:** the 40 numbered results: Proposition 1.1, Corollary 1.2, Theorem 1.3; Lemmas 2.1–2.4,
  Proposition 2.5; Lemmas 3.1–3.3, Corollary 3.4, Lemma 3.5, Theorem 3.6, Proposition 3.7, Lemmas
  3.9–3.17; Lemmas 4.1, 4.2, 4.4, Proposition 4.5, Lemmas 4.6, 4.7, Proposition 4.8, Lemma 4.9,
  Proposition 4.10, Lemmas 4.11–4.13, Corollary 4.14, Proposition 4.15, Lemmas 4.16 and 4.17.
  Proposition 4.8, Lemmas 4.12 and 4.13, Corollary 4.14 and Proposition 4.15 are in the corrected
  form of the corrigendum, with the normalization of item 1 below. Some results are split into
  parts, so that the 40 results are 61 theorems. They are proved without assuming any result cited
  by the paper.
- **Added statements:** six companion statements: the existence and uniqueness of the laws of the
  Lévy process $X$ and of its bridge, the fact that the law of the excursion is a probability
  measure, the almost everywhere measurability of the Vervaat transform and of the coding
  $Z\mapsto L(Z)$, and the almost sure closedness of $L(X^{\mathrm{exc}})$.
- **Not formalized:** the remarks (Remarks 3.8, 4.3, 4.18 and 4.19).
- **Versions:** Lean 4.35.0, Mathlib v4.35.0 (commit `56a005855ea17e0b0958f73ec801ae140b0a1679`),
  random-trees-lean v1.1.1 (commit `36f785f75a74ebbe35231a7976e0c8d97f70fdc8`).

## Result correspondence

Each theorem is stated in `MinimalFactorizationsLongCycle/Statements/`, in the file given in the
table, and proved there from `MinimalFactorizationsLongCycle/Proofs/`. All 67 are proved. "Entry"
says which Challenge restates the theorem: 1 for [Challenge.lean](Challenge.lean), 2 for
[ChallengeExcursion.lean](ChallengeExcursion.lean), and — if none does. Throughout,
$1\le K_n\le n-1$ for $n\ge2$. Codes such as (C1) refer to the
[corrections](#corrections-to-the-paper), and codes such as (F4) to the
[form choices](#form-of-the-statements).

| Paper | Lean | File | Entry | Statement and notes |
| --- | --- | --- | --- | --- |
| Proposition 1.1 | `proposition1_1` | `Section1` | — | law of the partition of the first $K$ factors, $1\le K<n$ |
| Corollary 1.2(i) | `corollary1_2_i` | `Section1` | — | for $n\ge3$, the first and the last $n-2$ factors have the same law |
| Corollary 1.2(ii) | `corollary1_2_ii_law` | `Section1` | — | exact law of the first transposition |
| Corollary 1.2(ii) | `corollary1_2_ii_borel` | `Section1` | — | the gap of the first transposition converges to the Borel law of parameter 1 |
| Corollary 1.2(ii) | `corollary1_2_ii_uniform` | `Section1` | — | its smaller endpoint, divided by $n$, converges to the uniform law on $[0,1]$ |
| Theorem 1.3(i), $c=0$ | `theorem1_3_i_zero` | `Main` | 1 | $(F_n,P_n)\to(\mathbf L_0,\mathbf L_0)$ (F7, F8) |
| Theorem 1.3(i), $c>0$ | `theorem1_3_i_pos` | `Main` | 1 | $(F_n,P_n)\to(\mathbf L_c,\mathbf L_c)$, for every law of the bridge (F7, F8) |
| Theorem 1.3(ii) | `theorem1_3_ii` | `Main` | 1 | $(F_n,P_n)\to(\mathbf L_\infty,\mathbf L_\infty)$ (F7, F8) |
| Theorem 1.3(iii) | `theorem1_3_iii_forest` | `Main` | 1 | $F_n\to\mathbf L_\infty$ (F7, F8) |
| Theorem 1.3(iii) | `theorem1_3_iii_partition` | `Main` | 1 | $P_n\to\mathbf L_0$ if $c=0$, $P_n\to\mathbf L_c$ if $c>0$ (F7, F8) |
| Lemma 2.1 | `lemma2_1` | `Section2` | — | number of minimal factorizations of a permutation |
| Lemma 2.2 | `lemma2_2` | `Section2` | — | blocks of the prefix product and components of the forest coincide |
| Lemma 2.3 | `lemma2_3` | `Section2` | — | Kreweras complement and complementary prefix; empty prefix allowed (C9) |
| Lemma 2.4(i)–(iii) | `lemma2_4_i`, `lemma2_4_ii`, `lemma2_4_iii` | `Section2` | — | corner indices of black vertices, one-based as in the paper |
| Proposition 2.5 | `proposition2_5` | `Section2` | — | the dual tree is a conditioned two-type BGW tree with shifted root |
| Lemma 3.1(i), (ii) | `lemma3_1_i`, `lemma3_1_ii` | `Section3Coding` | — | coding of the tree by a two-dimensional walk |
| Lemma 3.2(i), (ii) | `lemma3_2_i`, `lemma3_2_ii` | `Section3Coding` | — | cyclic lemma; rotation at the first minimum of the sums of $B_i-1$ (C9) |
| Lemma 3.3 | `lemma3_3` | `Section3Coding` | — | factorization of the endpoint law, for $n_3\ge-n_1$ (C9) |
| Corollary 3.4 | `corollary3_4_i`, `corollary3_4_ii` | `Section3Coding` | — | black-root formula; white-root formula for $n_\circ\ge1$ (C9) |
| Lemma 3.5(i) | `lemma3_5_i` | `Section3Coding` | — | existence and uniqueness of the Borel parameters |
| Lemma 3.5(ii) | `lemma3_5_ii`, `lemma3_5_ii_brownian` | `Section3Coding` | — | asymptotics of the variances, for $K_n/n\to0$ and for $K_n/\sqrt n\to c>0$ |
| Theorem 3.6 | `theorem3_6` | `Section3Limits` | 2 | both conditioned trees; paths on $[0,2]$ (F4, F5) |
| Proposition 3.7 | `proposition3_7` | `Section3Limits` | — | convergence of the conditioned walk to the bridge |
| Lemma 3.9 | `lemma3_9` | `Section3Limits` | — | black local limit theorem |
| Lemma 3.10 | `lemma3_10` | `Section3Limits` | — | white local limit theorem, at length $\lfloor uK_n\rfloor+j$ (C9) |
| Lemma 3.11 | `lemma3_11` | `Section3Limits` | — | unconditioned walks converge to $(W,X)$ on every finite horizon |
| Lemma 3.12(i)–(iii) | `lemma3_12_i`, `lemma3_12_ii`, `lemma3_12_iii` | `Section3Limits` | — | the root has one child; total variation on finite plane trees |
| Lemma 3.13 | `lemma3_13` | `Section3Limits` | — | black vertices have at most two children |
| Lemma 3.14 | `lemma3_14` | `Section3Limits` | — | exponential lower tail of the black walk |
| Lemma 3.15 | `lemma3_15` | `Section3Limits` | — | no black vertex has two children with at least $\varepsilon n$ descendants |
| Lemma 3.16 | `lemma3_16` | `Section3Limits` | — | bound on the black characteristic function |
| Lemma 3.17 | `lemma3_17` | `Section3Limits` | — | bound on the white characteristic function |
| Lemma 4.1 | `lemma4_1` | `Section4Laminations` | — | for the closure of $L(Z)$ (C2) |
| Lemma 4.2 | `lemma4_2` | `Section4Laminations` | — | $X^{\mathrm{exc}}$ satisfies (H0), (H1′), (H2), (H3) almost surely (C4, F6) |
| Lemma 4.2 | `lemma4_2_H1` | `Section4Laminations` | — | $X^{\mathrm{exc}}$ satisfies (H1) as printed almost surely |
| Lemma 4.4 | `lemma4_4` | `Section4Laminations` | — | reduction to $K_n$ or $n-K_n-1$; empty prefix allowed (C9) |
| Proposition 4.5 | `proposition4_5` | `Section4Trees` | — | under (H1′) (C4); paths on $[0,2]$ (F4) |
| Lemma 4.6 | `lemma4_6` | `Section4Trees` | — | $F_n$ and $P_n$ are eventually $7\varepsilon$-close |
| Lemma 4.7 | `lemma4_7` | `Section4Trees` | — | under (H1′) (C4) |
| Proposition 4.8 | `proposition4_8` | `Section4Trees` | — | scale $D^\circ_n/\sqrt{1-\gamma}$ (C1); maximum over $0\le i<n-K_n$ (C9) |
| Lemma 4.9 | `lemma4_9` | `Section4Laminations` | — | with $Z\ge0$ (C3) |
| Proposition 4.10 | `proposition4_10` | `Section4Trees` | — | deterministic convergence under (D0)–(D2) |
| Lemma 4.11 | `lemma4_11` | `Section4Trees` | — | local limit theorems, at length $\lfloor uK_n\rfloor+j$ (C9) |
| Lemma 4.12 | `lemma4_12` | `Section4Trees` | — | black scale $\sigma^\bullet_n\sqrt{n-K_n}$ (C1) |
| Lemma 4.13 | `lemma4_13` | `Section4Trees` | — | black scale $\sigma^\bullet_n\sqrt{n-K_n}$ (C1) |
| Corollary 4.14 | `corollary4_14` | `Section4Trees` | 1 | limit $X^{\mathrm{br}}+\sqrt{\gamma/(1-\gamma)}\,W^{\mathrm{br}}$ (C1) |
| Proposition 4.15 | `proposition4_15` | `Section4Trees` | — | scale $D^\circ_n/\sqrt{1-\gamma}$ (C1) |
| Lemma 4.16(i)–(iii) | `lemma4_16_i`, `lemma4_16_ii`, `lemma4_16_iii` | `Section4Trees` | — | (iii) for $k\ge1$ and a fixed $i_0$ (C9) |
| Lemma 4.17(i)–(iii) | `lemma4_17_i`, `lemma4_17_ii`, `lemma4_17_iii` | `Section4Trees` | — | (i) for any sequence of centred real random variables |

Added statements, proved:

| Lean | File | Entry | Statement |
| --- | --- | --- | --- |
| `exists_unique_igLevyLaw` | `Section4Laminations` | 1, 2 | for $c>0$, there is exactly one law on càdlàg paths of a Lévy process with the exponent of Section 3.1 |
| `exists_unique_igBridgeLaw` | `Section4Laminations` | 1, 2 | for $c>0$, there is exactly one law of its bridge from 0 to 0 in unit time |
| `isProbabilityMeasure_igExcursionLaw` | `Section4Laminations` | — | the law of the excursion is a probability measure |
| `aemeasurable_paperVervaat` | `Section4Laminations` | 1, 2 | the Vervaat transform is almost everywhere measurable under the law of the bridge |
| `aemeasurable_paperCadlagCompacts` | `Section4Laminations` | 1 | $Z\mapsto L(Z)$ is almost everywhere measurable under the law of $X^{\mathrm{exc}}$ |
| `lemma4_1_raw_ae` | `Section4Laminations` | — | almost surely, $L(X^{\mathrm{exc}})$ is equal to its closure (C2) |

The two measurability statements are needed because, in Mathlib, the image of a measure by a map
that is not almost everywhere measurable is a default value; they show that the laws of
$X^{\mathrm{exc}}$ and of $\mathbf L_c$ are genuine images.

## Corrections to the paper

Where a printed statement, a formula or a step it relies on is false, the Lean statements and
definitions use the corrected form.

1. **(C1) The constant of Corollary 4.14 and the scale of Propositions 4.8 and 4.15, in the
   corrigendum.** The corrigendum corrects Proposition 4.8, Lemmas 4.12 and 4.13, Corollary 4.14
   and Proposition 4.15, after an error in the proof of Lemma 4.12 pointed out by Victor Dubach. It
   normalizes the black walk by $D^\bullet_n=\sigma^\bullet_n\sqrt n$ and sets
   $\alpha_\gamma=\lim D^\bullet_n(n-K_n)/(D^\circ_n(K_n+1))=\sqrt\gamma/(1-\gamma)$. With this
   normalization, the first coordinate of the corrected Lemma 4.12, a sum of $\lfloor u(n-K_n)\rfloor$
   black offspring numbers divided by $D^\bullet_n$, has limiting variance $u(1-\gamma)$, not $u$:
   for $\gamma>0$ the limit is not a standard Brownian motion, and the constant $\sqrt\gamma/(1-\gamma)$
   is inconsistent with the corrigendum's own Lemma 4.12. The formalization uses the black scale
   $D^\bullet_n=\sigma^\bullet_n\sqrt{n-K_n}$. With it, Lemmas 4.12 and 4.13 hold with standard
   Brownian limits, Corollary 4.14 holds with the limit

   $$
   X^{\mathrm{br}}+\sqrt{\frac{\gamma}{1-\gamma}}\;W^{\mathrm{br}},
   $$

   and Propositions 4.8 and 4.15 hold with the scale $D^\circ_n/\sqrt{1-\gamma}$, which is
   $\sqrt{1+\alpha_\gamma^2}\,D^\circ_n$ for $\alpha_\gamma=\sqrt{\gamma/(1-\gamma)}$. For $\gamma=1/2$
   the coefficient is $1$, not $\sqrt2$. Theorem 1.3 is stated as printed.
2. **(C2) Lemma 4.1.** The union $L(Z)$ of chords need not be closed. For instance, let $Z(u)=u$ on
   $[0,1/4)$, $Z(u)=u+1/4$ on $[1/4,1/2]$ and $Z(u)=3(1-u)/2$ on $(1/2,1]$. It satisfies the
   hypotheses of the lemma. The chords starting just after $1/4$ converge to the chord joining the
   points of times $1/4$ and $2/3$, but $1/4$ is related to $5/6$, and the interior of the limit chord
   is not in $L(Z)$. The lemma holds for the closure of $L(Z)$, which is the form formalized. For
   $X^{\mathrm{exc}}$, $L(Z)$ is almost surely closed (`lemma4_1_raw_ae`), so $\mathbf L_c$ is the
   law of the paper.
3. **(C3) Lemma 4.9** is false without $Z\ge0$: take $Z(u)=-u(1-u)$, whose lamination is the circle,
   $K_n=n-1$ and the factorization $(1\,2),(1\,3),\dots,(1\,n)$. The partitions converge to the
   circle, while the forests contain chords close to diameters. The hypothesis $Z\ge0$ is added.
4. **(C4) Proposition 4.5 and Lemma 4.7** with (H1) as printed, which counts only the times $r$ where
   $Z_r=\inf_{[s,t]}Z$: there is a counterexample built on a càdlàg path with two equal minima
   attained as left limits. Both hold under (H1′): for all $0\le s<t\le1$, at most one $r\in(s,t)$
   satisfies $\min(Z_{r-},Z_r)=\inf_{[s,t]}Z$. Almost surely $X^{\mathrm{exc}}$ satisfies (H1′)
   (Lemma 4.2), so the argument for Theorem 1.3 is unaffected.
5. **(C5) Orientation.** The compact set of a graph is defined with the points $e^{2\pi\mathrm i j/n}$,
   while everything else in the paper uses $e^{-2\pi\mathrm i t}$. The formalization uses
   $e^{-2\pi\mathrm i t}$ throughout.
6. **(C6) Proof of Theorem 1.3(i) for $c>0$.** The probabilities of the events $A_n(\varepsilon)$
   and $B_n$ are said to tend to 0; those of their complements do.
7. **(C7) Proof of Proposition 3.7.** In the local limit of the white walk and in the resulting
   expansion of the density ratio, $d_{1-u}$ is evaluated at $+\hat B^{(n)}_u$, while the limit
   expression and the absolute continuity relation of the bridge use $d_{1-u}(-x)$: the sign is
   inconsistent.
8. **(C8) Range of $K_n$.** "For every $n\ge1$, $1\le K_n\le n-1$" is empty at $n=1$; the
   formalization assumes it for $n\ge2$.
9. **(C9) Boundary cases**, needed for the statements to be literally true. Lemmas 2.3 and 4.4 allow
   the empty product. Lemma 3.2(ii) rotates at the first minimum of the partial sums of $B_i-1$,
   both coordinates together. Lemma 3.3 allows a signed $n_3\ge-n_1$. The white-root formula of
   Corollary 3.4 requires $n_\circ\ge1$. In Lemmas 3.10 and 4.11 the length of the white walk is
   $\lfloor uK_n\rfloor+j$ with $j$ an integer. In Proposition 4.8 the maximum is over
   $0\le i<n-K_n$. Lemma 4.16(iii) is for $k\ge1$ and a fixed $i_0$.

## Form of the statements

- **(F1) Orientation.** Every compact set uses the point $e^{-2\pi\mathrm i t}$ at time $t$; the
  label $j$ sits at time $j/n$.
- **(F2) Compact sets as closures.** A compact set coded by a set of pairs of times is the closure of
  the union of the corresponding chords. A finite family with no chord gives the point $1$.
- **(F3) Random compact sets** are laws on the nonempty compact subsets of the closed disk, with the
  Hausdorff distance; joint limits are laws on pairs.
- **(F4) Padding.** Theorem 3.6 and Proposition 4.5 are stated in the Skorokhod space on $[0,2]$: the
  time $u\in[-1,1]$ of the paper is $u+1$, and paths are padded by $0$ before time $1$.
- **(F5) Vervaat transform.** $X^{\mathrm{exc}}$ is the Vervaat transform of the bridge rotated at its
  rightmost minimum, counting left limits, with value at $1$ equal to the left limit there.
- **(F6) (H1′).** The strengthened (H1) of item 4. The printed (H1) is kept as a separate condition.
- **(F7) Named limits.** Theorem 1.3 is stated with the explicit limits $\mathbf L_0$ (the unit circle),
  $\mathbf L_c$ (the image of the law of $X^{\mathrm{exc}}$ by $Z\mapsto L(Z)$) and $\mathbf L_\infty$
  (the Brownian triangulation), not with an existential limit. The results involving the bridge hold
  for every law satisfying its defining relation; `exists_unique_igBridgeLaw` shows there is one.
- **(F8) Range.** $1\le K_n\le n-1$ for $n\ge2$; Theorem 1.3(i) keeps $K_n\to\infty$, also for $c=0$.

## Proofs and their relation to the paper

The proofs follow the paper, with the repairs above. The Lévy process of Section 3.1, its bridge and
its excursion are constructed here, and Lemma 4.2, Theorem 3.6 and parts (i) and (iii) of Theorem 1.3
are proved here. Several results rest on results of the dependency random-trees-lean, which already
contains parts of the paper and of the corrigendum, with the normalization of item 1; the statement
files name them. Among them are Proposition 1.1, Lemmas 2.3 and 2.4, Proposition 2.5, Proposition
4.10, Lemmas 4.12 and 4.13, Corollary 4.14, Proposition 4.15, and the Brownian-regime limit used for
Theorem 1.3(ii), transferred to the compact sets used here (F2). The dependency supplies the
Skorokhod space, Brownian bridges, Lévy processes, plane trees and BGW laws, laminations and the
Brownian triangulation. The Challenges do not import it: they restate every definition they reach.

## Verification

The Challenges restate the compared results and every definition they use, importing only Mathlib.
Their `sorry`s are deliberate, since a Challenge only states.

- `Challenge.lean` (entry 1, 931 lines): the five parts of Theorem 1.3, Corollary 4.14, and the
  companions `exists_unique_igLevyLaw`, `exists_unique_igBridgeLaw`, `aemeasurable_paperVervaat` and
  `aemeasurable_paperCadlagCompacts`.
- `ChallengeExcursion.lean` (entry 2, 570 lines): Theorem 3.6, the companions
  `exists_unique_igLevyLaw`, `exists_unique_igBridgeLaw` and `aemeasurable_paperVervaat`, and
  `measurable_zeroPad` of random-trees-lean, which makes the padded laws genuine images. Theorem 3.6
  is kept in a separate entry for size.

Each Challenge also declares, with deliberate holes, the lemmas that Lean generates inside
definitions and the well-definedness facts that the definitions use; they are listed in
[comparator.json](comparator.json) and [excursion/comparator.json](excursion/comparator.json), so that
the comparison checks that their statements agree with those of the development, where they are
proved. Each Challenge has one definition hole, the metric structure `BGW.Skorokhod.instMetricSpace`
on the Skorokhod space. It is pinned by the compared theorem `dist_eq_j1Dist`, which equates its
distance with the $J_1$ distance; by Mathlib's `MetricSpace.ext`, two metric structures with the same
distance are equal, so the hole is determined, and with it the $J_1$ topology and the Borel
σ-algebra. The other 56 theorems are proved in the repository but not restated in a Challenge.

<!-- BEGIN VERIFICATION STATUS -->
**Verification status.** Local checks, December 2026. For each of the two entries
([comparator.json](comparator.json) and [excursion/comparator.json](excursion/comparator.json)), a
local version of the check of Lean's Comparator passed: the Challenge and the Solution agree on every
compared declaration and on every constant it reaches, they use only the permitted axioms, and the
Solution replays in the kernel checkers `leanchecker` and NanoDa. The strict build (`--wfail`) of the
library and of both Solutions passed. On 21 December 2026, the [CI](https://github.com/igor-kortchemski/minimal-factorizations-long-cycle/actions/runs/50783096811) and the full mechanical preflight of [Palomar](https://github.com/PalomarRegistry), run by the maintainer, passed on commit `fd91485` for both entries ([Theorem 1.3 and Corollary 4.14](https://github.com/igor-kortchemski/minimal-factorizations-long-cycle/actions/runs/50787681135), [Theorem 3.6](https://github.com/igor-kortchemski/minimal-factorizations-long-cycle/actions/runs/50787686355)); the only warning is that the Challenges exceed the preferred review size. Later commits change documentation only. This preflight is the submitter's check, distinct from Palomar's own verification of a submitted commit.
<!-- END VERIFICATION STATUS -->

The 67 theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`, and there
is no `sorry` outside the Challenges. The [CI workflow](.github/workflows/lean_action_ci.yml) builds
the library, both Solutions and both Challenges, and prints and checks the axioms of the 67 theorems.

## Review

All statements were drafted, audited against the paper by agents of several model families, and read
back blind before the proofs began. The statements of Theorem 1.3, Theorem 3.6 and Corollary 4.14,
including the coefficient $\sqrt{\gamma/(1-\gamma)}$, were approved provisionally by two independent
agent reviewers before the proofs began, while the author was away, and Igor Kortchemski ratified them on 20 December 2026,
after the proofs were complete. The statements have not changed since approval. The kernel checked
every proof; independent agents re-audited the proofs of the main results, of the corrected statements
and of the constructions of the Lévy process, its bridge and its excursion. Agent audits are not human
peer review, and no human line-by-line review of the proofs is claimed.
