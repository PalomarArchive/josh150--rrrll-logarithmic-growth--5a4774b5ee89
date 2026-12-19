# Logarithmic displacement of the blank RRRLL ant

**Project direction and maintenance: Josh Miller · Wander** | [Mathematical argument](PROOF.md) | [Lean statement](Challenge.lean) | [Verification](#verification)

How soon can an ant reach a distant site if every site tells it to turn right three times, then left twice, repeating forever? On a blank board, **the farthest distance reached grows at most logarithmically**. At least T/50 − 3 of the first T ticks have the original unit square on the ant’s right. Both bounds hold for every positive integer T.

A matching lower bound gives **Θ(log T)** growth of the record. Earlier work on escape clocks already implies this lower order. Here a direct visit count proves it within the same Lean development.

Each site keeps its own count. Start at (0,0) facing north with all counts zero. Read the count at the current site modulo five, turn right for 0, 1 or 2 and left for 3 or 4, increment that site's count and move one unit. East and south are positive.

For a positive integer T, two measurements use different endpoints.

* **M** is the largest of max(|x|, |y|) over the sites occupied at times 0 through T, including the final site.
* **H** counts times 0 through T−1 when the unit square on the right of the incoming heading has northwest corner (0,0). This is ordinary home time. Every such tick counts, whatever the board state.

For example, the first four moves go east, south, west and north around the initial square. At T = 4 we have M = 1 and H = 4, even though only one of those four departures was from the origin.

Thus the lower limit of H/T is at least 2%. The estimate allows consecutive home ticks and gives no fixed deadline for the next visit. It leaves open whether the fraction converges and how often the ant enters with all four corners unmarked.

## Why this walk

Every ant whose rule mixes left and right turns is known to leave any bounded region. That gives no speed, and finite simulations cannot settle the long-run rate. Some rules build highways and travel at a steady speed. Others, RRRLL among them, were seen to spread extremely slowly. This proof settles the order of growth for one such rule from its natural blank start, with no assumption about random or typical boards. In particular the blank RRRLL ant never settles into a highway, since a repeating pattern with a net shift would make the record grow linearly.

The intended audience is researchers in cellular automata and discrete dynamical systems. The argument may also interest readers who use finite certificates to control a deterministic walk over unlimited time.

## Exact bounds

[Blank.logarithmicGrowth](Solution.lean) applies [Ant.logarithmicGrowth](Main.lean) directly. In natural numbers, with subtraction truncated at zero, it proves

    T ≤ 50(H + 3)
    50^(M−2) ≤ 49^(M−2) · T
    T ≤ 20^(5M+1).

Thus H ≥ T/50 − 3. Taking real logarithms gives the explanatory form

    (log T / log 20 − 1)/5 ≤ M ≤ 2 + log T / log(50/49).

For M ≤ 2 the upper bound already holds. Otherwise divide the middle inequality by 49^(M−2) before taking logarithms.

### How loose are the constants?

The constants are far from sharp. In a separate simulation to T = 10⁹, which is not part of this package or the proof, the record was M = 25 and 22.2% of ticks were at home.

| At T = 10⁹ | Proved | Simulated |
|---|---|---|
| Record M | 2 ≤ M ≤ 1027 | 25 |
| Home share H/T | at least 2%, less 3 ticks | 22.2% |

The result is the logarithmic order and a positive share of time at home. The bounds are not numerical predictions.

## Binary logarithms

[Blank.binaryOrder](Solution.lean) applies [Ant.binaryOrder](Order.lean). For b = T.log2, the floor of the base-two logarithm, Lean checks both inequalities directly.

    b ≤ 25M + 5
    M ≤ 35b + 36

The lower bound concerns the record. The ant can be close to home at late times. The claims cover only this deterministic blank start. Stronger home percentages, sharp asymptotic constants, limiting frequencies, altered boards, arbitrary time windows and other rules are outside these targets.

## Prior work and contribution

**The observed walk.** Tim McNamara’s [November 2026 study](https://github.com/timclicks/turmite-autoresearch/blob/7ee107391a15b6ab7bdd7b28ebbfd3288c4457c0/experiments/active/2026-11-survivor-slow-growers/README.md#L92-L125) tested a logarithmic model for slow-growing ants. The [RRRLL measurements](https://github.com/timclicks/turmite-autoresearch/blob/e380b1ee9190a018428fb4fe224582035bc06da7/experiments/active/2026-11-survivor-slow-growers/results/growth_fit.csv#L90) give longest bounding-box sides of 35, 42, 49, 56 and 64 at successive powers of ten from 10⁷ to 10¹¹ moves. The individual fit was ambiguous. See the [study’s qualifications](https://github.com/timclicks/turmite-autoresearch/blob/7ee107391a15b6ab7bdd7b28ebbfd3288c4457c0/experiments/active/2026-11-survivor-slow-growers/README.md#L275-L286). A box side B counts sites along its longer axis, so M + 1 ≤ B ≤ 2M + 1.

**A proposed mechanism.** [slow-ants](https://github.com/rayhandestian/slow-ants/tree/362ea7e0e731ffb04584599e8aca2f2d5facdd85), published by rayhandestian on 15 November 2026, studies the same walk as a path between grid corners. It [measures](https://github.com/rayhandestian/slow-ants/blob/362ea7e0e731ffb04584599e8aca2f2d5facdd85/README.md?plain=1#L307) RRRLL visits falling by a factor of about 15/8 per row and gives a [heuristic](https://github.com/rayhandestian/slow-ants/blob/362ea7e0e731ffb04584599e8aca2f2d5facdd85/README.md?plain=1#L210-L212) for radius growing like log T. Its [derivation](https://github.com/rayhandestian/slow-ants/blob/362ea7e0e731ffb04584599e8aca2f2d5facdd85/docs/derivation.md?plain=1#L82-L92) gives a general parity argument that places the odd vertices at home and the walker, as in our proof. The passage from its finite counting to the blank walk on the infinite grid rests on stated assumptions. Its authors say the repository was produced by an AI model and that no human has checked the mathematics. We found no proof there of the displacement or home-time bounds below.

**The geometry.** [Gale, Propp, Sutherland and Troubetzkoy](https://arxiv.org/pdf/math/9501233#page=3), §3, draw an ant's path as arcs around cell corners using Truchet tiles, and credit the key idea to Bernd Rümmler. Their §4 uses a graph of tile diagonals and the parity of its degrees to explain recurrent symmetry for rules whose cyclic runs all have even length. RRRLL has a run of three, so that theorem does not apply here. The faces and marked edges in our proof belong to the same geometric tradition.

**What was known about escape.** [Gajardo, Lutfalla and Rao, p. 3](https://arxiv.org/pdf/2409.10124#page=3) explain unboundedness for mixed rules. [Hao Ke’s escape clock](https://zenodo.org/records/23844652) and [imfinn’s Lean square-exit bound](https://github.com/imfinn/langton-two-black/blob/1c3d0391f78ce208cb78dcd87e18e6b162116dfd/positive_speed/Langton/SquareCritical.lean#L54-L88) concern the classical two-color ant. For mixed rules including RRRLL, Josh Miller’s earlier [Optimal separated clocks for cyclic Langton ants, Theorem 2](https://github.com/josh150/langton-separated-clocks/blob/b963550442e85f7870bfa06ff5e691fd81a0d8e3/paper/MANUSCRIPT.md#L50-L60) already implies logarithmic lower growth. All T moves stay inside the square of side 2M + 1. A clock gaining at least one per internal move must have span at least T. The earlier theorem bounds the required span exponentially in the side length, forcing M to grow at least logarithmically.

**What this proof adds.** An escape deadline tells us how long the ant can stay inside a square. The upper bound here tells us how early the blank RRRLL ant can reach a distant layer. The proof also bounds the fraction of time spent at home. A targeted literature and code review through 18 December 2026 found no earlier proof of these two bounds for this start. The search was not exhaustive.

The proof uses the face parity invariant from the even-L case following equation (17) in [Hao Ke’s Theorem 6.1](https://zenodo.org/records/23844710). The Lean development derives this invariant from the walk and combines it with excursion reduction, a finite search and accounting for deleted turns.

## Proof guide

The key distinction is between a turn that keeps the same face and a turn that crosses to another. Repeated crossings require preparation. Counting that work shows that each new distance layer can retain at most 49/50 of the previous layer's time at a first record. In the opposite direction, a bounded square can accommodate only exponentially many visits in its radius.

1. [Plane](Plane.lean) defines the physical walk. Its `inside` theorem bounds every observed site and [Upper](Upper.lean) proves attainment in `maximum`. [Raw](Raw.lean) follows each tick and bounds crossings from the five-step site clocks.
2. [Reduce](Reduce.lean), [Visible](Visible.lean) and [Blocks](Blocks.lean) shorten five-tick returns while preserving visible marks and the active face. This bounds the length of a completed stay away from home.
3. [Search](Search.lean) and [Check](Check.lean) bound the score of a finite search. [Packed](Packed.lean), [Geometry](Geometry.lean) and [Entry](Entry.lean) show why actual stays fit the search.
4. [Debt](Debt.lean), [Stay](Stay.lean) and [Runs](Runs.lean) track missing turns and unfinished stays. [Debit](Debit.lean) and [Main](Main.lean) charge missing turns to deletions without counting them twice. [Example](Example.lean) is a separate worked check.
5. [Main](Main.lean) obtains the home estimate with three ticks of slack. At a first face record the last crossing survives reduction, removing that slack and giving the upper bound. [Traffic](Traffic.lean) counts visits toward the east and south for the lower bound. [Order](Order.lean) converts the powers to binary logarithms.

## Verification

Use [Lean 4.37.0](lean-toolchain) with bundled Std. The [Lake manifest](lake-manifest.json) has no external packages. With this toolchain on PATH, run from the repository root

```sh
sh replay.sh
lake build
```

[Replay](replay.sh) checks the physical definitions and target signatures against the standalone Challenge, then compiles all proof files serially in a fresh directory. It checks the search roots and both pairs of axiom reports. Only [Challenge](Challenge.lean) has two intentional statement placeholders. [Solution](Solution.lean) imports the proofs independently. See the [clean log](verification/replay.log) and [axiom reports](verification/axioms.log). The search roots use no axioms. The two results use only `propext`, `Classical.choice` and `Quot.sound`.

### Sandboxed Comparator check

On Linux with Bubblewrap installed, run the comparison as an unprivileged user in a fresh checkout before building anything else. If you ran the build above, use a separate clean checkout.

```sh
bash scripts/compare.sh
```

The [recorded Linux run](verification/comparator.log) checked a pre-release snapshot from a clean Git archive in a Debian 13 ARM64 VM. The log names its commit, `a0603ec`, which predates this repository's history. The Lean sources, [Comparator configuration](comparator.json) and Lake build files in that snapshot are identical to the ones here, with the hashes listed in [SHA256SUMS](SHA256SUMS). Later edits changed only documentation, metadata and the recorded log. The check ran `lake comparator --config comparator.json --paranoid` with Lean 4.37.0 and Bubblewrap 0.12.0. All six kernels accepted the solution for [both targets](comparator.json). The log retains the commit, environment and complete Comparator output, omitting only VM startup messages.

### Palomar preflight

[Metadata](formalization.yaml) follows the [Palomar contribution policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md). With Python 3, PyYAML 6.0.3, curl and tar, run `sh scripts/metadata.sh` to download the [pinned verifier](https://github.com/PalomarRegistry/PalomarSubmission/tree/caa497978142027688f3644be6a876fc0a797180) and repeat the [metadata check](verification/metadata.log). The [preflight](.github/workflows/palomar-preflight.yml) runs only by manual dispatch and declares the operator a responsible author or maintainer. Local checks do not establish registry acceptance.

## Origins and credit

Josh Miller created Wander, directed this investigation and suggested exploring worm algorithms. Claude Opus 5.5 selected Langton ants for study. Claude Fable 5.2 reproduced slow RRRLL growth in simulation and flagged the rule for follow-up. Codex connected the observations to [Tim McNamara’s earlier census](https://github.com/timclicks/turmite-autoresearch/blob/e380b1ee9190a018428fb4fe224582035bc06da7/research-outputs/data-papers/rule-census/rule_census.csv).

Codex sessions developed nested returns, reverse pairing, the Ising-inspired weighted search, localization and the traffic argument. Further sessions formalized the proof in Lean and prepared this package. Separate Codex and Claude sessions reviewed the argument and its correspondence with the formal development. A separate Codex session reviewed prior literature and code. The [proof account](PROOF.md) is adapted from an internal draft that a Codex session (GPT-6.3 Astra) wrote for this project on 18 December 2026. The draft was never published or shared outside the project. The [source record](formalization.yaml) gives its SHA-256. To our knowledge this repository is the first presentation of the upper bound, the home-time bound and the combined logarithmic order. The lower order was already implied by the earlier clock theorem. No independent human review or priority claim is implied.

## AI provenance and rights

These materials were generated by AI under Josh Miller’s direction. To the extent Josh Miller holds copyright in the project’s own materials, he licenses those rights under the [MIT License](LICENSE). This notice does not assert copyright in otherwise unprotected AI-generated material. Third-party material and dependencies retain their original terms and notices. See [NOTICE](NOTICE) for scope and provenance.

Josh Miller’s role is project direction and responsible maintenance. The AI production account above identifies the systems that generated the mathematical arguments, exposition and proof code.
