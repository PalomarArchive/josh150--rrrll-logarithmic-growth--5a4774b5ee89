# How far can a blank RRRLL ant get?

Josh Miller · Wander · Mathematical account, adapted from an unpublished internal draft of this project ([source record](formalization.yaml))

Start north at the origin of the square lattice. Each site independently cycles through three right turns followed by two left turns, initially at the first right. Each tick reads the current site, advances its counter, turns a quarter turn and moves one unit. Write X_t for the position after t ticks and H(T) for the number of times at t = 0,…,T−1 when the unit face to the right of the incoming heading is the original such face.

The home and upper bounds for every integer T ≥ 1 are

    H(T) ≥ T/50 − 3,
    max_{0 ≤ t ≤ T} ‖X_t‖∞ ≤ 2 + log(T)/log(50/49).

A long maximum-distance record can coexist with many returns. To reach the next layer the ant must spend time preparing crossings, and some of that time must be spent closer in. The proof quantifies this cost for the actual walk, without postulating a distribution of initial boards.

## The visible path

Use east and south as positive coordinates. Label a face by its northwest corner. Initially this is (0,0). A right turn advances clockwise to the next corner of the same face. A left turn crosses at the present corner to the diagonally opposite face, then advances clockwise one corner there from the crossing. This follows by checking north at the northwest corner and rotating. Only labels with even coordinate sum occur. They form a square graph under diagonal steps. Each physical site is one edge joining the two selected faces incident there. In coordinates ((x−y)/2,(x+y)/2) this graph has unit axial steps and clockwise order is preserved. Graph distance to home is max(|x|,|y|).

This picture of a path circling corners, with each site joining two of them, follows the Truchet tile representation in [Gale, Propp, Sutherland and Troubetzkoy, §§3–4](https://arxiv.org/pdf/math/9501233#page=3), who credit the key idea to Bernd Rümmler. They also track degree parity in a graph of tile diagonals. Their recurrence theorem needs every cyclic run to have even length, which RRRLL does not satisfy.

The [slow-ants derivation, step 2](https://github.com/rayhandestian/slow-ants/blob/362ea7e0e731ffb04584599e8aca2f2d5facdd85/docs/derivation.md?plain=1#L82-L92), published in November 2026, also gives this corner picture and a parity argument for walks of this kind.

The parity argument below specializes the even-L case of [Hao Ke’s Theorem 6.1, pp. 6–7](https://zenodo.org/records/23844710), immediately after equation (17). In the five phases of RRRLL, the number of left turns already taken in the current cycle is odd only at phase 4.

Mark an edge exactly when its site is waiting for the second left. Write the five reads as R,R,R,A,E. A adds a mark, E erases one, and a marked edge forces E. Crossing toggles the parity of marked degree at the two endpoints while moving the active face between them. Thus the odd-degree set is the symmetric difference of home and the active face, by induction from the empty board.

Allow either R or A on an unmarked read in a visible path. In a finite prefix repeatedly substitute a single R for A R R R E whenever the two crossings are at the same site. This restores the same corner and mark set at the end of the substitution as the original five moves. It removes four ticks from the visited child face and keeps the parent tick. No new crossing appears. Stop when no substitution is possible. The result obeys the visible rules. The physical phase counters apply only before reduction.

Each completed stay away from home following an entry has length k counting all subsequent reads up to and including its exit. At least one edge at the active face is marked. A stay of length four requires the first three ports unmarked. By odd degree only the entry edge is then marked, and it is scanned last. This would be an A followed by three rights and E on that edge, already removed. Longer stays are impossible. The unfinished part has at most three rights.

## Paying for repeated crossings

Take any contiguous block of completed away stays. For consecutive exits at the same site within the block, if the first is E and the second A, charge at the latter exit the positive part of three minus the number of intervening reduced rights at this site. Start with no charges outstanding. Write D for total charge.

**Finite lemma.** The sum of 20k−49 over the block, minus 6D, is at most 47.

If a block beat 47, take its suffix starting just after a minimum partial sum, allowing the empty prefix. All partial sums in this suffix are nonnegative and its total still beats 47. Resetting the charges only drops possible charges against earlier erasures. All those inequalities survive.

It suffices to explore such suffixes. Rotate the entry to the west port of the origin. At each active face complete its four edges in each of the eight odd masks consistent with known bits. Scan clockwise after the entry port. At ports k=1,2,3 try exiting, adding 20k−49 and deducting six per unit still due on this edge. Discard a negative running score. Toggle the bit, set the amount due to three for E or zero for A, and continue at the opposite face with the reverse incoming port. To skip a port it must be unmarked. Count a right there, reducing any outstanding amount by one down to zero. Every actual suffix is included by choosing its actual bits and exits at each step. Ignoring outside constraints can only add possibilities.

[Check.lean](Check.lean) proves that the encoded search has maximum length 29 and maximum score 47. The two maxima have separate witnesses. The test fails at zero fuel, so a successful check with fuel 30 rules out a branch of length 30. The two possible incoming bits are checked by kernel reduction in [Root0](Root0.lean) and [Root1](Root1.lean).

[Geometry](Geometry.lean) and [Entry](Entry.lean) justify the encoding for a real segment. Each edge has a three-bit digit at an address derived from its doubled midpoint. The stride is 64 and the center is (32,32). Address uniqueness is needed only out to the first 30 steps. [Stay](Stay.lean) implements the suffix argument by restarting the score when an extension would make it negative.

## The local estimate

For any set S of tracked faces excluding home, write V(S) for the number of raw ticks in S before time T, C(S) for the number of raw A or E moves across edges incident to S (at least one endpoint in S), and S⁺ for S together with all its graph neighbors. Then

    20 V(S) ≤ 49 C(S) + 20 t,        C(S) ≤ (2/5) V(S⁺),

where t ≤ 3 is the age in reduced rights of the final uncompleted stay if its face is in S, and zero otherwise. In particular V(S) ≤ (49/50)V(S⁺)+3. This applies to disconnected and infinite S because the prefix is finite.

**Proof.** Perform the full reduction described above. Take N to count deletions with child in S. Each replaces the parent tick by a stay on the same face and removes four child ticks. Each such deletion consumes two original crossing events incident to S. They are distinct throughout reduction since no crossing is created.

Split completed reduced stays on faces in S into maximal consecutive runs. Each stay starts just after its incoming crossing and includes its outgoing crossing. Write L for their total number and b for the number of nonempty runs. Each run starts after a distinct surviving entry from outside S since the initial face is home. The L exits have source in S. The b entries have source outside S and so are disjoint from those exits. Therefore

    L + b + 2N ≤ C(S).

Use fresh deficits in each run. A charged pair must consist of an earlier E exit and a later A exit at the same site in that run. **The earlier E has both endpoints in S**, since otherwise that exit would end the run. Both endpoints of the charged site thus lie in S. Between these surviving crossings there were at least three physical rights there. Distinct charged gaps at a site have disjoint interiors. Every missing original right at that site was one of the three child rights removed in a deletion. Assign each lost original right to the deletion that directly removes it, even when a later deletion consumes the replacement. That child is in S since both endpoints are. New synthetic rights can only reduce the deficit. Thus total deficit D ≤ 3N, with no shell correction.

The finite lemma uses only odd active degree, forced crossing of marks, no immediate backtrack in the reduced away path, and the exit-based deficit within a segment. It therefore applies to each run, forgetting the entry and all earlier deficits. Summing over completed lengths k,

    20 V(S) = 80 N + 20 Σ k + 20 t
            ≤ 80 N + 49 L + 47 b + 6 D + 20 t
            ≤ 49 (2N + L + b) − 2b + 20 t
            ≤ 49 C(S) + 20 t.

At an individual raw site, initial segments of RRRAE repeated have crossing fraction at most 2/5 (the only remainder with a crossing has one crossing in four reads). All raw reads at sites incident to S are from S⁺. This proves the estimate. The Lean proof uses the crossing fraction for distance thresholds and allows three terminal rights in general or zero at a new face record.

## Home time and maximum distance

Taking S all away faces recovers H ≥ T/50−3. Write T_d for the pre-turn time at distance at least d and ρ=49/50. For any stop, taking S to be the complement of a radius d−1 ball gives T_d ≤ ρ T_{d−1}+3, hence T_d ≤ ρ^d T + 150(1−ρ^d). For first arrival at distance m≥1 stop just after entering that face. It is a new face, so the last crossing adds a mark, survives all deletions and leaves t=0 simultaneously for all S. At this first-record stop we therefore have T_d ≤ (49/50) T_{d−1}. Since T_{m−1}≥1,

    m ≤ 1 + log(T)/log(50/49).

For any horizon T≥1 apply this to its maximum's first attainment. In site maximum norm the position differs by at most one from the right face's NW corner. Face graph distance equals the maximum norm of that corner by the diagonal lattice change of basis. The site bound is therefore 2 + log(T)/log(50/49). No stationary law or statistical fit is used. This does not give the Ising frequencies or a sharp coefficient. The README compares the constants with a simulation.

## Why the record must grow

[Miller’s separated-clock theorem](https://github.com/josh150/langton-separated-clocks/blob/b963550442e85f7870bfa06ff5e691fd81a0d8e3/paper/MANUSCRIPT.md#L50-L60) already implies logarithmic lower growth. We give a direct proof using the fixed arrival axes that also appear in [Gajardo, Lutfalla and Rao’s unboundedness argument, p. 3](https://arxiv.org/pdf/2409.10124#page=3).

Fix a time T and write M for the record. Every departure lies in the square of side 2M+1 centered at the origin. A site q of diagonal index d = x+y has two neighbors on diagonal d+1, one east and one south. Let v(q) count departures before T.

The color of q fixes the axis of arrival because both alternate every step. At an even site the ant arrives vertically. On the fifth read it turns left, so either it came from the south or it leaves to the east. At an odd site the arrival is horizontal. On the first read it turns right, so either it came from the east or it leaves to the south. These selected reads recur every five visits.

In [Traffic.lean](Traffic.lean), the theorem named `traffic` accounts for the two possible ends of each neighbor visit and for the boundaries of the time interval. Dropping a nonnegative arrival credit and bounding the final-site indicator by one gives

    floor(v(q)/5) ≤ 2(v(east) + v(south)) + 3.

Consequently v(q)+1 ≤ 10((v(east)+1) + (v(south)+1)). Induct on n to prove v(q)+1 ≤ 20^n whenever d+n > 2M. For n=0 the site lies outside the square. For the induction step both neighbors qualify at the previous level. Since d ≥ −2M inside the square, take n=4M+1 and sum over the square to get

    T ≤ (2M+1)² · 20^(4M+1) ≤ 20^(5M+1).

The last step uses (2M+1)² ≤ 20^M, starting at one and growing by a factor at most nine per layer. This gives the lower bound on M.

## From powers to floor logarithms

Write b = floor(log₂ T) for T ≥ 1. Since 20 ≤ 2⁵, the last estimate gives b ≤ 25M+5. In the other direction 50³⁵ ≥ 2 · 49³⁵. If M−2 were at least 35(b+1), the upper record inequality would force T ≥ 2^(b+1), a contradiction. Hence M ≤ 35b+36. [Order.lean](Order.lean) carries out this argument in natural numbers.
