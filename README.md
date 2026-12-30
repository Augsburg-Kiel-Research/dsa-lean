# Offline dynamic storage allocation

**Klaus Jansen and Tobias Mömke**

This repository formalizes Theorems 1–5 of
[*Offline dynamic storage allocation: an EPTAS and bounds for small requests*](https://hexagonmath.org/2612.11505v1)
(Hexagon 2612.11505v1, 29 December 2026) in Lean 4.
It includes the unrestricted deterministic EPTAS, the reduction to integer
heights, the nearly linear RAM algorithm,
the reduction to polynomially many queues and the sharper bound for
small requests. The [search results](#searches) and
[joining results](#joining-requests) specify the extra hypotheses for
the faster algorithms.

The [combined draft](#lower-bounds-in-the-combined-draft) adds running
time lower bounds and a counterexample for joining. This repository
includes the binary reduction to DSA, its running time analysis and a
separate reduction to Round-SAP and Round-UFP.

Each request occupies a fixed contiguous block throughout a nonempty half-open
lifetime. The objective is to minimize the maximum occupied height.

The [authors’ note](NOTES.md) records the independent, concurrent
development of the two schemes and credits Raman’s contribution to the
later refinement. The Lean proofs follow the account in our manuscript.

The [published source](https://hexagonmath.org/src/2612.11505v1/files)
is `DSA-JansenMoemke2912.tex`. Its [SHA-256 digest](https://hexagonmath.org/api/v1/works/2612.11505v1/source)
matches the manuscript used for the formalization
(`eb5f6a95be7947288485059d24f5f978019216ffb15794112f466cc91c651a02`).

## Main theorems

Write $n$ for the number of requests and $d=\lceil1/\varepsilon\rceil$
for the inverse accuracy rounded up. In Theorem 3, $L$ counts RAM input
bits. In Theorem 5 and the boxing results, $L$ denotes the peak load,
$h$ the maximum request height and $x=h/L$. The two reductions and the
small-request bound concern nonempty instances.

| Manuscript | Lean declaration | Guarantee |
| --- | --- | --- |
| Theorem 1 | [`DSA.unrestricted_storage_allocation`](DSA/Main.lean) | A single deterministic multitape machine returns a $(1+\varepsilon)$-approximate placement. Integral heights give integral bottoms. |
| Theorem 1, bit bound | [`DSA.unrestricted_run`](DSA/BitTime.lean) | The same machine runs in $2^{2^{O(d\log(2d))}}N^{O(1)}$ time with absolute constants. |
| Theorem 2 | [`DSA.reduction_on_tapes`](DSA/IntegerReduction.lean) | One integer instance of at most $n$ requests with approximation loss at most $1+\varepsilon$. Construction and recovery are polynomial in $d$ and their respective input lengths. |
| Theorem 3 | [`DSA.ram_storage_allocation`](DSA/NearRAM.lean) | A fixed serial binary RAM computes a $(1+\varepsilon)$-approximation in $2^{2^{O(d\log(2d))}} L \log^{O(1)}(2+L)$ bit time, including addresses. |
| Theorem 4 | [`DSA.queue_reduction_on_tapes`](DSA/QueueTape.lean) | An integer instance of at most $n^2$ requests in $d^{O(1)}$ queues. Construction and recovery run in polynomial time in $d$ and the binary input length. |
| Theorem 5 | [`DSA.Machine.Boxing.Fine.sharper_boxing`](DSA/SmallMachine.lean) | Polynomial bit time, rational addresses and relative excess $O((x\log^4(2/x))^{3/11})$ for $x=h/L$. |
| Appendix, equal-height boxes | [`sharpLayout_spec`](DSA/BoxSharpMachine.lean) and [`elementary_boxing`](DSA/BoxFifth.lean) | Pointwise load bound for every $p\ge 2$ and a polynomial-time packing with relative excess $O((x\log(2/x))^{1/5})$. |

The input consists of rational $0<\varepsilon\le1$ and a list of rational
start times, end times and positive heights. Let $N$ be the
[binary encoding length](DSA/Encoding.lean), including the accuracy. [`DSA.allocate_spec`](DSA/Main.lean) compares the output
with every feasible packing using real addresses, including on an empty
input. [`unrestricted_run`](DSA/BitTime.lean) quantifies the tape count,
finite state space, machine and time constants before the input. The run
starts with blank work tapes and halts with the output and clean work
tapes. [`bitBound_input`](DSA/BitTime.lean) gives the concrete time bound

$$
 b\,2^{2^{a d(1+\lfloor\log_2 d\rfloor)}}(N+1)^c
$$

for fixed natural numbers $a,b,c$. The algorithm is intended for a
complexity proof. Its parameter dependence makes direct execution
impractical even for small examples.

For nonempty inputs the [integer reduction](DSA/ReductionTapeSpec.lean)
bounds the integer peak $K$ by $\log(2K)=O(d\log(2d))$ and the number
of distinct heights by $O(d^2\log(2d))$. Construction is polynomial in
$d$ and $N$. Recovery also takes the encoded rational placement as input.
Both [machines](DSA/ReductionTapeRaw.lean) compute $d$ from the original
binary input. [Their time and space](DSA/ReductionTapeUnary.lean) are
bounded by $c(d+1)(4d+4+2L)^b$, with $L$ the encoded input length of the
respective machine. A real packing of either reduced integer instance can be
[rounded down](DSA/IntegerReduction.lean) to integral bottoms without
increasing its height. An optimal rational
packing always exists.

The proof uses the finer rounding ratio $1+1/D$ and unit $h_0/D$, with
$D=1024\lceil8/\varepsilon\rceil$. [ReductionOptimum](DSA/ReductionOptimum.lean)
shows why the boxes may be fixed before the optimum is known.

### RAM input, output and running time

[`RAM.storage`](DSA/NearRAM.lean) uses two read-only banks. The first
contains the starts followed by the ends. The second contains the
accuracy followed by the heights. Each rational is a signed numerator
and a positive denominator in lowest terms. Here $L$ is the sum of
the [binary lengths](DSA/RAMCompare.lean) of these $6n+2$ words, with
a sign bit on each word. The machine computes the ranks, the peak and
the reduction parameters from these inputs.

For absolute constants $A,C$ the formal bound is

$$
 C\,2^{2^{A d(1+\lfloor\log_2 d\rfloor)}}(L+1)
 (2+\lfloor\log_2(L+1)\rfloor)^{306}.
$$

The [serial program](DSA/PeakRAMPipelineDispatch.lean) consists of at
most 512 fixed nodes. Each computational node runs a finite integer RAM
program. A fork runs both children in sequence and charges both runs.
[Stream semantics](DSA/PeakRAMPipelineFuel.lean) verify the transfer
of output to the next bank, including the cost of emitting each word.
The [cost model](DSA/RAM.lean) charges bit lengths for memory addresses,
data and arithmetic operands and results. Multiplication, division and
remainder are primitive operations with an additional squared logarithm
in their price. The theorem uses this arithmetic cost model.

The output consists of a signed exponent $e$ and the $n$ integers
$y_i\le 64n^2d$ in input order. The bottoms are $2^e y_i$. For integral
heights the same words also encode feasible integral bottoms by taking
$\lfloor 2^e y_i\rfloor$. On empty input the answer is the single word
zero. The result is unchanged for every fuel bound at least as large as
the charged running time.

For endpoint ordering the implementation uses an odd-even sorting
network. It computes $d$ exactly and uses accuracy $1/(4d)$ for the
integer reduction. Height rounding uses guarded shifts and integer
division. The [RAM proof guide](#ram-implementation) follows the
subroutines from preprocessing through recovery.

## Dependencies and license

The [toolchain](lean-toolchain) pins Lean 4.37.0. The [manifest](lake-manifest.json)
pins Mathlib 4.37.0, CSLib and CSLib Frontier at the same revisions as
[WTAP](https://github.com/Alimi-Moemke-Research/wtap-lean/tree/6df0fc79ac653f3561065491e1ebe4af4421e2c4).
The formalization is licensed under [Apache 2.0](LICENSE).
The [project metadata](formalization.yaml) records the mathematical sources,
AI assistance and review status.

## Verification

With Elan installed, run the following from the repository root.

```sh
lake exe cache get
bash verify.sh
```

The cache step downloads compiled Mathlib dependencies and is optional.
The script builds [DSA.lean](DSA.lean) and [Solution.lean](Solution.lean),
runs [regression tests](Tests.lean) on empty, repeated and touching requests,
and [checks axiom dependencies](Audit.lean) of all safe declarations in the
proof modules, including private helpers. Only `propext`, `Classical.choice`
and `Quot.sound` are allowed.

### Palomar and Comparator

[Challenge.lean](Challenge.lean) states Theorems 1–5 and five additional results using Lean, Mathlib and
CSLib. It gives the packing conditions, encodings and RAM semantics without
importing the DSA proofs. Its ten `sorry` placeholders mark the statements
for comparison. [Solution.lean](Solution.lean) proves each statement from
the development without importing the Challenge. The proof modules contain
no placeholders.

The [Comparator configuration](comparator.json) selects the following
declarations in the namespace `DSA.Palomar`.

| Theorem | Declaration | What to check |
| --- | --- | --- |
| 1 | `unrestricted` | One machine works for every input and accuracy, including empty instances. |
| 2 | `integerReduction` | One integer instance suffices. Recovery accepts any encoded rational placement satisfying the approximation bound. |
| 3 | `nearlyLinear` | The fixed serial RAM pays for the lengths of addresses, operands and output. |
| 4 | `queueReduction` | The reduction outputs a queue identifier per request. Ordering each group by start and then end gives the queue. |
| 5 | `smallRequests` | The additive excess above peak load satisfies the eleventh-power inequality. |
| Draft | `matchingRecovery` | Explicit observations from the packing suffice to recover a large matching and derive the gap. |
| Draft | `gapDecision` | A single approximate output decides the given gap promise at the specified accuracy. |
| Draft | `doubleCover` | For every list length there is a double cover with a linear matching deficit. |
| Draft | `formulaGap` | From a nonempty three-position formula, construct an integral strip instance. Check its exact peak, satisfiability equivalence, recovery, logarithmic gap and constant-load variant. |
| Draft | `satGap` | A fixed polynomial-time machine takes an arbitrary CNF to a binary list of jobs. Satisfiable formulas fit at the peak. Otherwise every feasible height is at least $K(1+c/\log_2 K)$ for a fixed $c>0$. |

On Linux with Bubblewrap installed, run the comparison from a fresh checkout.

```sh
lake comparator --config comparator.json
```

The [appendix results](#equal-height-boxes), [searches](#searches) and
[joining results](#joining-requests) are included in the full build and
axiom audit. The comparison covers the ten declarations above.

## Lower bounds in the combined draft

The working draft *Offline dynamic storage allocation: an EPTAS and running
time lower bounds* (30 December 2026) keeps Theorems 1–5 of v1.
The lower bounds are additions to that version.

[WireResults](DSA/Hardness/WireResults.lean) contains the reductions
from SAT, NP-hardness and the running time lower bounds.
The standalone `satGap` target includes the polynomial-time SAT
reduction, with binary variable names, empty clauses and repetitions.
The other lower bounds, including the sharper running time exclusions,
are checked in the full library build and axiom audit.

### Guide to the lower bounds

The table gives entry points for the combined draft. In this section,
names starting with `Wire` are in the namespace `DSA.Hardness`.

| Question | Lean entry point |
| --- | --- |
| Which deterministic results use the same SAT source? | [`Wire.lower_bounds`](DSA/Hardness/WireFinal.lean) |
| What if the number of heights is fixed? | [`Wire.Caps.deterministic`](DSA/Hardness/WireCaps.lean) |
| What if the maximum height is small? | [`Wire.GridProgram.root_hard`](DSA/Hardness/WireGridRoot.lean) |
| What if an optimal packing of the relaxation is supplied? | [`Wire.Advice.Shaped.np_hard`](DSA/Hardness/WireAdviceShape.lean) |
| How large can the deficit of a double cover be? | [`Parity.obstruction_sharp`](DSA/Hardness/JoinParityExact.lean) |
| Can a polynomial width always suffice on the queue outputs? | [`Wire.QueueSearch.no_polynomial`](DSA/Hardness/WireQueueObstruction.lean) |
| What changes with bounded error? | [`Wire.Randomized.lower_bounds`](DSA/Hardness/WireRandomized.lean) and [`Wire.Randomized.sharp_of_sat`](DSA/Hardness/WireRandomizedPeak.lean) |

### From a list of clauses to an allocation instance

[Basic](DSA/Hardness/Basic.lean) gives the underlying construction.
For any input with $M>0$ clauses, `Triples.Basic.output` constructs
the instance directly from its literal positions. The equivalence
`feasible_iff` holds for all such inputs. The quantitative statements
also use a bound on the number of occurrences. The separate
`formulaGap` comparison expresses these guarantees without importing
the construction.

* [Source](DSA/Hardness/Source.lean) constructs the numbered triples
  from a formula with $M$ three-position clauses and at most $b_0$
  occurrences per variable. Repeated literals are allowed. The least
  admissible length $m=(3^\ell+1)/2$ satisfies $21M\le m\le63M$.
  Each coordinate value occurs between one and six times. The list
  always has a double cover. A satisfying assignment yields a perfect
  matching.
* [Soundness](DSA/Hardness/Soundness.lean) turns any matching missing
  $\mu$ triples into an assignment violating at most $\rho_0\mu$
  clauses, where $\rho_0=\max\{1,\lfloor b_0/2\rfloor\}$. A variable
  with a missing cycle position is set by majority. Missing first pairs
  and missing cycle positions use disjoint slots. If every assignment
  violates at least $\beta M$ clauses, the matching deficit is at least
  $\beta m/(63\rho_0)$.
* [Distinguished](DSA/Hardness/Distinguished.lean) builds the coordinate
  lists. [Routing](DSA/Hardness/Routing.lean) assigns copies to ranks
  in all three lists, preserving their class throughout. The same
  proof handles a perfect matching and a double cover.
* [Parity](DSA/Hardness/Parity.lean) gives an explicit family with a
  double cover. Among $m$ triples, each of the $q$ values in each
  coordinate occurs twice with the indicated multiplicities, while
  every matching has at most $q-\lfloor m/4\rfloor$ triples.
* [Division](DSA/Hardness/Division.lean) derives the order of the
  three children from occupied cells at five snapshots and verifies
  the intended placement. [Merge](DSA/Hardness/Merge.lean) confines
  each head merge and its replacements to one gap.
* [HeadTime](DSA/Hardness/HeadTime.lean) gives explicit lifetimes
  for the head and waiting requests and their replacements. For $h$
  merges and unit $a$ the instance has $1+9h$ requests.
  [HeadPrefix](DSA/Hardness/HeadPrefix.lean) proves that each of its
  $1+5h$ slots has load $K=(2h+1)7a$ and that height $K$ suffices.
  In every real packing of height below $K+a$, the surviving requests
  have height $7a$ and alternate in address order, starting and
  ending with red.
* [PrefixBuild](DSA/Hardness/PrefixBuild.lean) appends all $\ell-z$
  rounds of red and blue divisions. The construction has $7m+r-7$
  requests, $1+5h+8(\ell-z)$ slots and maximum height $3w$, where
  $r=3^z=2h+1$ and $w=K/r$. It preserves the load and gives an
  alternating placement at the peak.
* [PrefixLoss](DSA/Hardness/PrefixLoss.lean) reads an arbitrary
  integral placement of that prefix at height $K+D$, where $D<w/7$.
  If $B=7b$, at most $(1+120(\ell-z)/b)D$ of the $m$ gaps fail
  to have width $B$. In particular, at the basic scale $b=120L$,
  at least $m-2D$ separate rooms remain. The proof derives the
  [two phases](DSA/Hardness/RoundData.lean) from the live jobs and
  [updates the lists](DSA/Hardness/Advance.lean) for each round.
* [Splice](DSA/Hardness/Splice.lean) keeps precisely the terminal
  blue requests for the entire suffix. [Embed](DSA/Hardness/Embed.lean)
  places an assignment of the suffix to separate rooms into the
  prefix grid. [RoomFit](DSA/Hardness/RoomFit.lean) proves confinement
  and bounds the outside load by $RB+D$ when $R$ rooms are missing.
  [Regular](DSA/Hardness/Regular.lean) obtains the regular rooms from
  the live requests in any such placement.
* [Calendar](DSA/Hardness/Calendar.lean) compiles replacement events
  into half-open lifetimes. [CalendarLoads](DSA/Hardness/CalendarLoads.lean)
  bounds the peak between checkpoints for changes that move all
  heights in one direction. [CalendarStart](DSA/Hardness/CalendarStart.lean)
  proves uniqueness of every role in a regular room from the initial
  table and subsequent single-role changes.
  [CalendarOrder](DSA/Hardness/CalendarOrder.lean) rules out an arrival
  before the previous occupant leaves.
  [Actions](DSA/Hardness/Actions.lean) defines the sequence of rank,
  coordinate and class tests.
* [Spacing](DSA/Hardness/Spacing.lean) proves local division rigidity
  and charges failed interval tests to unused cells.
  [Trimming](DSA/Hardness/Trimming.lean) bounds the losses when trimming
  and subdividing numbered lists. [Loss](DSA/Hardness/Loss.lean) sums
  these estimates over the levels.
* [Ranks](DSA/Hardness/Ranks.lean) proves that the two orders of bit
  tests force agreement throughout the middle of a sequence.
  [Address](DSA/Hardness/Address.lean) derives rank constraints from
  checkpoint data. [Decode](DSA/Hardness/Decode.lean) bounds the number
  of lost rooms and extracts a matching.
* [Compile](DSA/Hardness/Compile.lean) executes the instruction
  sequence. [TestRead](DSA/Hardness/TestRead.lean) recovers a matching
  from regular rooms using their live requests.
  [TestSeat](DSA/Hardness/TestSeat.lean) constructs the intended
  placement from the routing plan. [TestPeak](DSA/Hardness/TestPeak.lean)
  and [TestFloor](DSA/Hardness/TestFloor.lean) bound the load throughout.
* [Reduction](DSA/Hardness/Reduction.lean) combines the two parts.
  The prefix and suffix observations used in the intermediate
  [recovery lemma](DSA/Hardness/Recovery.lean) are no longer hypotheses
  of the formula gap. Every real packing of height $H$ yields a matching
  of size at least $q-9(\lfloor H\rfloor-K)$ and an assignment violating
  at most $9\rho_0(\lfloor H\rfloor-K)$ clauses. A matching deficit of
  $\gamma m$ forces relative excess at least $\gamma/(15120\log_2 K)$.
* [HeightsReduction](DSA/Hardness/HeightsReduction.lean) gives exactly
  $5(\ell-z)+10$ distinct heights before optional filling, with minimum
  $210L-1$ and maximum $3K/3^z$.
  [HeightsEncoding](DSA/Hardness/HeightsEncoding.lean) bounds the
  number of requests $n_0$ by $84Lm$, with $10n_0\le K\le30n_0$.
* [BasicFill](DSA/Hardness/BasicFill.lean) achieves constant load at
  every rational time in the horizon by adding at most $m(56Lm+16)$
  unit requests. It preserves all feasible real heights.
  [SplitTestBasic](DSA/Hardness/SplitTestBasic.lean) gives an optimal
  packing after splitting all requests up to any cutoff at least
  $210L+1$, even on an unsatisfiable input.
* [RoundsGap](DSA/Hardness/RoundsGap.lean) uses $m=21M$ without padding,
  demands 5, 6 and 7, and capacity 24. Both Round-SAP and Round-UFP
  require exactly $m$ copies in the satisfiable case. With
  $\gamma=\beta/(21\rho_0)$ the No case requires at least
  $m(1+\gamma/(250L))$ copies.
* [OneCall](DSA/Hardness/OneCall.lean) and
  [RoundsDecision](DSA/Hardness/RoundsDecision.lean) give the decision
  thresholds for the concrete instances under the source gap promise.
* [Transfer](DSA/Hardness/Transfer.lean) separates the two promised cases
  at $d=C\lceil\log_2 S\rceil$ and gives an integer test for rational
  outputs. [Exponent](DSA/Hardness/Exponent.lean) proves that a sublinear
  inner exponent gives a time bound of $2^{\lfloor\sqrt S\rfloor}$
  times a polynomial after this substitution, assuming a polynomial
  bound on the output length of the reduction.
* [TwoRead](DSA/Hardness/TwoRead.lean) extracts a matching from the
  actual job identities in rooms of width $4h+2$, for every $h\ge3$.
  Each comparison uses six changes and only heights $h,h+1$.
  [TwoSeat](DSA/Hardness/TwoSeat.lean) routes any number of labeled
  copies. There are $42L+11$ full checkpoints, including nine during
  initialization. At a class switch, the old and new roles determine
  the intermediate counts.
* [TwoRounds](DSA/Hardness/TwoRounds.lean) proves the Round-SAP and
  Round-UFP gap for demands 3 and 4 and capacity 14. With $m=21M$
  and $L=\lceil\log_2 m\rceil$, the No case requires at least
  $m(1+\gamma/(442L))$ copies for the same $\gamma=\beta/(21\rho_0)$.
  The deficit bound is $(420L+109)(N-m)$ for $N$ copies.
* [JoinResults](DSA/Hardness/JoinResults.lean) proves the two joining
  lower bounds for arbitrarily large common peaks $P$.
  In `shortest_pairs`, joining pairs of unit requests in one queue
  increases the optimum by at least
  $P/(114240\lceil\log_2\lfloor P\rfloor\rceil)$.
  All requests initially have height at least one, and at most
  $26\lceil\log_2\lfloor P\rfloor\rceil$ labels suffice.
  In `integer_pairs`, a single fixed $r\in\{2,3,4\}$ suffices.
  Joining a unit to a request of height $r-1$ throughout one queue
  increases the optimum by at least $P/(285600\lceil\log_2 P\rceil)$.
  Both proofs use the same [unsplit family](DSA/Hardness/JoinLoss.lean).
* [WidthResults](DSA/Hardness/WidthResults.lean) gives arbitrarily
  small rational $a>0$ and normalized instances with peak and optimum
  one and at most $Q\le 1/a$ queues. For each such instance the
  consecutive-batch benchmark exceeds $1+5a$ simultaneously for
  every admissible $M\le 2^{1/(571200a)}$.
* [ThreeGap](DSA/Hardness/ThreeGap.lean) gives a square-root gap
  for exactly the heights $5,6,32$. With $m=2u^2$ rows after padding,
  the peak is $K=32m$. [ThreeOutput](DSA/Hardness/ThreeOutput.lean)
  constructs the timed instance and proves that a packing of height
  $K+D$ gives a matching with deficit at most $299uD+1976$.
  [ThreePaddingRepeat](DSA/Hardness/ThreePaddingRepeat.lean) takes
  a fixed number of disjoint copies before padding. For
  $\gamma_3=\beta/(32\rho_0)$ the two cases are feasibility at $K$
  and height at least $K+(\gamma_3/2392)\sqrt K$.
* [GridGap](DSA/Hardness/GridGap.lean) proves both logarithmic gaps
  for smaller requests. Put $m=\ell^2(3^\ell+1)$,
  $L=\lceil\log_2 m\rceil$ and $\gamma'=\beta/(126\rho_0)$.
  The two arrays have maximum height exactly $K/(2\ell^2)$.
  In the first, $K\le336m$ and the relative excess in the No case
  is at least $\gamma'/(10752\log_2 K)$. It uses $5\ell+5$ distinct
  heights, with only 18 and 24 in the tests.
  In the second, $K\le3360mL$ and the relative excess is at least
  $\gamma'/(73920\log_2 K)$. It uses $5\ell+6$ distinct heights.
  [GridOutputComplete](DSA/Hardness/GridOutputComplete.lean) gives
  constant-load variants at both scales.
* [GridWall](DSA/Hardness/GridWall.lean) bounds the number of parents
  that lack a wall on either side by
  $(48u+5)\lfloor D/a\rfloor+50$, where $a$ is the wall height.
  [GridChambers](DSA/Hardness/GridChambers.lean) counts exact rooms
  after all ternary divisions. [GridRead](DSA/Hardness/GridRead.lean)
  extracts a matching from any integral packing. At width 84, every
  underfull room at a required checkpoint has at least six vacant cells.
* [BisectFormula](DSA/Hardness/BisectFormula.lean) proves half-integral
  optimal placements after bisecting every request up to height
  $210L+1$ on the basic instance, with or without the unit fillers.
  This holds for every nonempty formula.
* [SixGap](DSA/Hardness/SixGap.lean) gives exactly the heights
  $5,6,7,12,24,48$ at peak $48m$ for $m=2u^2$. With
  $L=\lceil\log_2 m\rceil$ the relative excess is at least
  $\gamma_3/(25920uL)$. [FixedDecision](DSA/Hardness/FixedDecision.lean)
  tests rational outputs on both fixed-height constructions using
  only integer products and comparisons.
* [ClauseOutput](DSA/Hardness/ClauseOutput.lean) accepts width-three
  CNF lists, including empty clauses, the empty conjunction and sparse
  variable names. [Expansion](DSA/Hardness/Expansion.lean) constructs
  a regular graph of degree $D=257^{12}$ on the occurrences of each
  variable. Each occurrence gets its own variable. The directed
  consistency clauses give an occurrence bound of $1+3D$ and transfer
  a promise gap $\beta\le1/2$ to $\beta/(1+3D)$.
  [OccurrenceRepair](DSA/Hardness/OccurrenceRepair.lean) proves that
  majority decoding never increases the number of violated clauses.
  The resulting DSA instance fits at its peak exactly when the original
  list is satisfiable.
* [ArityCountFormula](DSA/Hardness/ArityCountFormula.lean) covers
  every fixed number $t$ of rounds. It constructs a grid of odd side
  $r\ge7$ with $m=r^2(r^t+1)$ rows. The instance has at most $11t+6$
  distinct heights, peak $3360r^{t+2}L$ and at most $(56L+35)m$
  jobs, where $L=\lceil\log_2 m\rceil$. For the padded matching gap
  $\gamma_t$, every No packing has relative excess at least
  $\gamma_t/[r(64\cdot840(t+4)+24C_t)]$, where
  $C_t=240^t(106+21t)$. The copy count depends only on the gap,
  the occurrence bound and $t$.
* [ArityRoundLoss](DSA/Hardness/ArityRoundLoss.lean) counts red runs
  separately between each pair of retained walls. Replacing a head
  of either color by an alternating triple adds one red run.
  [AritySwaps](DSA/Hardness/AritySwaps.lean) allows the successful
  intervals to change from one iteration to the next.
  [ArityTimeRecovery](DSA/Hardness/ArityTimeRecovery.lean) applies
  the resulting loss bound to the actual packed timetable, including
  the case of zero rounds. The
  [accuracy bound](DSA/Hardness/ArityCountPower.lean) gives an
  explicit integer decision threshold and the power saving in the
  parameter exponent.
* [Four](DSA/Hardness/Four.lean) and [Five](DSA/Hardness/Five.lean)
  treat local alternative constructions.

### Binary reductions and running time

[WireGap](DSA/Hardness/WireGap.lean) prints a list of integer triples
in binary. Its peak $K$ lies between $10n$ and $30n$, every endpoint
is at most $n$, and there are at most $5\lceil\log_2 K\rceil+10$
heights. Every height $h$ satisfies
$16\lceil\log_2 K\rceil\le h$ and $h\lceil\log_2 K\rceil\le39K$.
An accepting instance packs at the peak. In a rejecting instance
every feasible height is at least $(1+c/\log_2 K)K$ for a fixed $c>0$.

[WireSource](DSA/Hardness/WireSource.lean) proves polynomial time on
a deterministic multitape machine, including the rotation tables,
the generation of requests and the conversion to binary.
[WireAnswerQuery](DSA/Hardness/WireAnswerQuery.lean) checks an upper
estimate or a list of bottoms by integer comparisons. A solver receives
$d$, the exact peak and the job list. Its guarantee is required only
on the promised inputs. The threshold is inclusive at $(1+1/d)K$.

[SourcePCP](DSA/Hardness/SourcePCP.lean) supplies the gap with the
arithmetic PCP in the pinned CSLib Frontier. Its reduction has a
polynomial clause bound and rejection fraction $1/(3\cdot2^{77})$.
The theorem `Wire.np_hard` concerns the list of binary triples alone.
It quantifies over all languages distinguishing the two cases.
[WireConclusions](DSA/Hardness/WireConclusions.lean) transfers the time
bounds and `Wire.main` instantiates them. A single integer $C>0$ works
for the basic instance, its constant-load variant and both fixed
capacities. The result gives NP-hardness of
every separating language and excludes a factor
$2^{O(2^{(1-\delta)d/C})}$ times a polynomial in the input length
for $0<\delta<1$ under the Satisfiability Hypothesis. The theorem
also gives the weak, quasipolynomial and logarithmic variants with
their respective SAT or complexity assumptions. Under SH the
[height argument](DSA/Hardness/WireCaps.lean) rules out
$2^{O(d^{g(k)})}$ times a polynomial for every sufficiently large
height cap $k$ when $g(k)=o(k)$, even with separate machines for
different caps.

* [Constant load](DSA/Hardness/WireFillPromise.lean) holds on a
  nonempty interval, with at most $K^2$ requests and at most
  $5\lceil\log_2 K\rceil+11$ heights.
* [The two grid reductions](DSA/Hardness/WireGridTransfer.lean)
  give the same types of exclusions with their own constants.
  The [exact height sets](DSA/Hardness/WireGridQueryPalette.lean)
  include the maximum $K/(2\ell^2)$.
* [Round-SAP and Round-UFP](DSA/Hardness/WireRounds.lean) use capacity
  $14$ with demands $3,4$ or capacity $24$ with demands $5,6,7$.
  One hardness theorem covers both. Even a count feasible for Round-UFP
  with the absolute guarantee measured against Round-SAP would suffice
  to distinguish the two cases.
  [The decision versions](DSA/Hardness/WireRoundDecision.lean) also
  allow arbitrary answers inside the full gap. The relative excess is
  at least $\gamma/(442\lceil\log_2 m\rceil)$ for capacity 14 and
  $\gamma/(250\lceil\log_2 m\rceil)$ for capacity 24.

### Supplying a packing of the relaxation

[Advice.all_modes](DSA/Hardness/WireAdviceHalves.lean) gives one
constant for six cases. In each case the input includes the cutoff
and the bottom addresses of an optimal packing at the peak after
relaxing the short jobs. Both ordinary and constant-load instances
are covered. In the first two cases each selected job splits into
units. The cutoff is $210L+1$ or $211\lceil\log_2 K\rceil$. In the
third case every job of height at most $210L+1$ splits into two
halves, and addresses are given in half-units.

[The unit coloring](DSA/Hardness/WireColor.lean) works in the
original list order. [The bisection program](DSA/Hardness/WireTwinSchedule.lean)
computes a double cover, routes both copies of every rank, and
tracks the two addresses through all replacements.
[The certificate](DSA/Hardness/WireCertificate.lean) checks an
address per piece, in order, and proves optimality of the supplied
placement. [The reduction](DSA/Hardness/WireAdviceReduction.lean)
accounts for all additional input bits.
[The restricted variants](DSA/Hardness/WireAdviceShape.lean) impose the
same shape bounds on the original list, including when it is the
initial segment of the constant-load instance. The decision result
allows arbitrary answers throughout the interior of the gap.

### SAT hypotheses

[The width-three hypotheses](DSA/Hardness/WireHypotheses.lean) count
occurring variables plus clauses. For the [variable-count
version](DSA/Hardness/WireHypothesesVariables.lean) of the logarithmic
hypothesis the source parameter is just the number $v$ of occurring
variables. [Normalization](DSA/Hardness/VariableNorm.lean) deletes
tautologies and repeated clauses before the reduction. The bound is
$(2v+1)^3$ clauses regardless of the binary variable names. One
accuracy constant works for both the original and the constant-load
instances.

### Bounded error

[Randomized.transfer](DSA/Hardness/Randomized.lean) uses a fair-coin
multitape machine which must halt within its clock for **every** random
tape. A single call preserves success probability at least $2/3$ on
each input. The polynomial-time preprocessor and answer test are
deterministic. The [bounded-error results](DSA/Hardness/WireRandomized.lean)
use the corresponding randomized hardness assumptions. They include
both placements and estimates, the variable-count version, the
[peak and height exponents](DSA/Hardness/WireRandomizedNear.lean),
[decision gaps](DSA/Hardness/WireRandomizedPeak.lean) and
[extensions to supplied packings, smaller requests and round problems](DSA/Hardness/WireRandomizedExtra.lean).

### Restrictions on the solver

[WireCommon](DSA/Hardness/WireCommon.lean) keeps a common accuracy constant
for the basic family, constant load, the six supplied packings and the
two capacity restrictions. [WireBasicShape](DSA/Hardness/WireBasicShape.lean)
allows the solver to rely on the size and height bounds as well as on
validity. In particular $10n\le K\le30n$ and the endpoints are at most $n$.

[The smaller-request reduction](DSA/Hardness/WireGridTight.lean)
also works for solvers restricted to
$h_{\max}\lceil\log_2 K\rceil^2\le128K$ and at most
$5\lceil\log_2 K\rceil+7$ distinct heights. Before filling there are
$20n\le K\le60n$ and all endpoints are at most $n$. After filling the
load is exactly $K$ on a nonempty horizon, and there are at most $K^2$
jobs. [The same running time exclusions](DSA/Hardness/WireCommon.lean)
apply to both variants. The [decision proofs](DSA/Hardness/WireGridDecision.lean)
use the job list alone. Since $h_{\max}\lceil\log_2 K\rceil^2\le128K$,
a relative gap $c/\log_2 K$ also gives an
[additive gap](DSA/Hardness/WireGridRoot.lean) of at least
$(c/12)\sqrt{K h_{\max}}$.

### Quantitative bounds for peak and height caps

For [every fixed cap](DSA/Hardness/WireCaps.lean) $k\ge6$, SH excludes a
$(1+1/d)$-approximation with running time $2^{O(d^{k/11})}N^{O(1)}$.
Take
$t=\lfloor(k-6)/11\rfloor$. Then $11t+6\le k$ and $k/11<t+2$.
In particular, for a given $g(k)=o(k)$, the exponent $g(k)$ is
excluded for **every sufficiently large** $k$, even for separate
machines with different polynomial overheads. The same calculation
applies under bounded-error SH in the randomized model.

The sharper bounds in terms of peak and for each individual cap use
a [near-linear clause bound](DSA/Hardness/WireNear.lean).
If the source has $O(S\log^q S)$ clauses, the images satisfy
$K=O(S\log^{q+1}S)$ and, for $11t+6$ heights,
$d^{t+2}=O(S\log^q S)$. The [fixed-height reductions](DSA/Hardness/WireFixedNear.lean)
give $d^2=O(S\log^q S)$ for heights $5,6,32$ and
$d^2=O(S\log^{q+2} S)$ for heights $5,6,7,12,24,48$.
Here $S$ counts clauses after conversion to width three, padded to
at least two. The reductions charge the full binary input length
separately in their polynomial factors.

[Wire.sharp](DSA/Hardness/WireSharp.lean) collects the seven
quantitative exclusions. For a measure $k$ with
$k^n=O(S\log^r S)$ it excludes exponent $O(k^e)$ for $0\le e<n$
under SH, and $o(k^n/\log^{r+a} k)$ under the logarithmic
hypothesis with exponent $a$. The exponent is in the running
time factor that multiplies a polynomial in the input length.
The [peak decision problems](DSA/Hardness/WirePeakResults.lean)
ask only for a distinction between the following cases. Any answer
inside the gap is allowed. Each problem is NP-hard on binary lists
of jobs alone. The sharper running time lower bounds apply even
when the exact peak is supplied.

| Restrictions | Yes | No |
| --- | --- | --- |
| [Basic family](DSA/Hardness/WirePeakBasic.lean) | Fits at $K$ | Every feasible height is at least $K(1+c/\log_2 K)$ |
| [Basic family with constant load](DSA/Hardness/WirePeakFilled.lean) | Fits at $K$ | Same gap, with the same $c$ |
| [Heights 5, 6 and 32](DSA/Hardness/WirePeakThree.lean) | Fits at $K$ | Every feasible height is at least $K+b\sqrt K$ |
| [Heights 1, 5, 6 and 32 with constant load](DSA/Hardness/WirePeakFour.lean) | Fits at $K$ | Same gap, with the same $b$ |
| [Smaller requests](DSA/Hardness/WirePeakGrid.lean) with $2h_{\max}\lceil\log_2 K\rceil^2\le81K$ | Fits at $K$ | Every feasible height is at least $K(1+c'/\log_2 K)$ |

The first two rows have $K=O(S\log^{q+1} S)$.
The last three have $K=O(S\log^q S)$ with the original exponent $q$.
All three gap constants are positive. One extra slot of unit jobs
guarantees that all four heights occur in the fourth row. Adding
the units preserves every feasible height.

[Wire.lower_bounds](DSA/Hardness/WireFinal.lean) supplies a common
SAT source, including the near-linear bound, for these conclusions.
The proof of that bound uses the [wrapped de Bruijn SAT verifier](DSA/NearLinear/WrappedDeBruijnSATVerifier.lean).
For each tape it constructs a [small circuit](DSA/NearLinear/WrappedDeBruijnSATCircuits.lean).
The [clauses](DSA/NearLinear/WrappedDeBruijnSATClauseGadgets.lean)
share the bits of the same proof across tapes. A rejected tape then
forces a violated clause, regardless of the auxiliary bits.
[Gap amplification](DSA/NearLinear/WrappedDeBruijnSATGap.lean)
produces the same constant rejection fraction as the polynomial-size
source. The SAT size comparison uses that the original number of
clauses plus literal occurrences is at most four times the number of
clauses after splitting to width three.

The [adapted proof](DSA/NearLinear/WrappedDeBruijnSATGap.lean) uses the Apache-licensed
[CSLib Frontier development](https://github.com/cslib-community/cslib-frontier/tree/80378d1ddb624069d77b04fe37379d6533dbf08a)
with the pinned Lean and CSLib versions. [NOTICE](NOTICE) records the
changes. The computational hypotheses in the running time statements
are explicit. The SAT reductions themselves need no gap hypothesis.

## How the approximation proof fits together

[ComparisonTheorem](DSA/ComparisonTheorem.lean) proves the comparison
and approximation guarantee. For any nonempty finite family and positive
rational accuracy, `sweep_exists` gives prepared trials on which the
deterministic sweep returns a feasible rational placement within
$1+\varepsilon$ of every feasible real height. It also bounds the total
number of candidate extensions over all guesses. The theorem
`sweep_guarantee` applies to every implementation satisfying `Prepared`.

* [DrawWalk](DSA/DrawWalk.lean) bounds the number of descendants in which
  a draw can still matter. [DrawPanels](DSA/DrawPanels.lean) fixes the
  reserve and band tests simultaneously on these paths.
* [MaskPanels](DSA/MaskPanels.lean) transfers the reserve tests to all
  slots. [ReserveScoreEstimates](DSA/ReserveScoreEstimates.lean) proves
  the required bounds for the entire route.
* [BandPanels](DSA/BandPanels.lean) handles fresh draws.
  [ReserveImposedLoss](DSA/ReserveImposedLoss.lean) bounds the combined
  loss from earlier frozen cells by $1/S^2$.
* [ComparisonPlan](DSA/ComparisonPlan.lean) assigns each request one
  location throughout its lifetime. [TransferPlacement](DSA/TransferPlacement.lean)
  constructs an integral placement from fractional transfers.
  [HomeCost](DSA/HomeCost.lean) accounts for overflow.

[SweepUniform](DSA/SweepUniform.lean) covers normalization, the outer
loop, the table search, reconstruction and integral output.
[CertifiedSweep](DSA/CertifiedSweep.lean) supplies the comparison and
the polynomial-time [local packing routine](DSA/BoxMachinePack.lean).
[SweepTinySolver](DSA/SweepTinySolver.lean) verifies both the tape cost
and the mathematical specification of the compressor. [Main](DSA/Main.lean)
combines these results for the explicit function `DSA.allocate`.

## Equal-height boxes

Let $h$ be the maximum request height, $L$ the peak and $x=h/L$.
For every integer $p\ge 2$, [the boxing machine](DSA/BoxSharpMachine.lean)
constructs boxes of height $2ph$ and the internal offsets of all requests.
At each time $t$ the [load bound](DSA/BoxSharpPointwise.lean) is

$$
 L_{\mathrm{boxes}}(t) \le (1+c/p)L_X(t)
       + 4\cdot10^{11}hp^4(1+\lfloor\log_2 p\rfloor),
$$

where $c=10$ for $p\ge 8$ and $c=1100$ otherwise. Both $p$ and the
heights have binary encodings. The [packing machine](DSA/BoxChoiceTape.lean)
chooses $p$ from $k=\lfloor\log_2(L/h)\rfloor$ using integer arithmetic.
For nonempty inputs [`elementary_boxing`](DSA/BoxFifth.lean) proves
polynomial bit time and height at most $L+E$, where

$$
 E^5 \le (6\cdot 10^{13})^5 h(k+1)L^4 .
$$

Since $k+1\le\log_2(2/x)$, taking fifth roots gives the appendix bound.

## Supporting results

* [The model](DSA/Basic.lean) uses rational endpoints and heights. A
  competitor can use any real bottom for each label. [Bounds](DSA/Bounds.lean)
  gives the load lower bound and the stacking upper bound.
* [The integer sweep](DSA/Integer.lean) finds a true optimum. A peak of
  $K$ permits searching up to $K^2$ by [interval coloring](DSA/Coloring.lean).
  [Exact rational optimization](DSA/Scale.lean) also proves attainment.
  Clearing denominators can make this exact algorithm very expensive.
* [Geometric rounding](DSA/Rounding.lean) and
  [boundedRange_algorithm](DSA/TrialCount.lean) give an executable
  $(1+\varepsilon)$ approximation when $L \le 2^b h_i$ for every request,
  where $b=a(d+1)(1+\lfloor\log_2 d\rfloor)$, $d=\lceil1/\varepsilon\rceil$,
  and $a$ is fixed. The proof bounds the integer peak, the number of
  distinct heights and the number of placement trials.
* [Unit boxing](DSA/BoxUnit.lean) gives a partition with a pointwise load
  bound and fixed internal addresses. The proof includes the recursive
  reuse of partially occupied rows. [BoxUnitRun](DSA/BoxUnitRun.lean)
  implements the splitting of unit rows. [BoxPack](DSA/BoxPack.lean)
  computes the individual rational addresses and is used in each trial. [Small requests](DSA/BoxSmall.lean)
  proves the explicit threshold for the EPTAS. [Local packing](DSA/LocalPacking.lean)
  applies it to arbitrary subsets assigned to a destination.
* [Grid sizes](DSA/Parameters.lean) and [trial normalization](DSA/Normalize.lean)
  give the explicit bound $k+1\le D^5$, control the smallest threshold
  and place the enlarged envelopes in the unit strip at a feasible guess.
* [Time marking](DSA/TimeMarks.lean), [cuts](DSA/TimeCuts.lean) and
  [depth](DSA/TimeDepth.lean) bound the widths of long and partially
  present requests and the number of stages. [TimeTree](DSA/TimeTree.lean)
  defines the child slots and the requests passed to each child.
  [TimeLayers](DSA/TimeLayers.lean) builds all depths. [TimeOwner](DSA/TimeOwner.lean)
  proves that each flexible request has a unique last node and meets
  an endpoint of each deeper node it touches.
  [Virtual copies](DSA/TimeVirtual.lean) inherit disjoint envelopes.
  [The root of a trial](DSA/Root.lean) bounds entering and leaving width
  per unit by $6(1+2S)$ using the mark and both ends of each child.
  [TimeCopy](DSA/TimeCopy.lean) bounds the number of grid-variation
  representatives by $S^{200}$ for a fixed copy.
* [Restoring long requests](DSA/SweepSeatScale.lean) turns a compatible
  ranked placement into an assignment of nominal heights. The proof
  traces each non-overflow use to a real or virtual source.
  [Auxiliary intervals](DSA/BoxIntervals.lean) keep fixed internal
  placements and support transfers to later destinations.
  [Tiny compression](DSA/BoxCompress.lean) works for all later destination
  restrictions with an always-available overflow strip. [Expansion](DSA/BoxExpand.lean)
  gives a bound on active objects and recovers the original labels.
  [The common-slot case](DSA/BoxPivot.lean) includes zero outside height.
* [Shared-cell search](DSA/SweepSearch.lean) is correct given the
  construction of trials and the comparison placement.
  [Fractional box assignments](DSA/SweepComparison.lean) can be used
  when their supports and budgets meet the stated conditions.
  [Reserve accounting](DSA/ReserveComparison.lean) gives a conditional
  bound along a time path. [Simultaneous fixing](DSA/ReserveFixing.lean)
  is proved for finite families of tests with bounded dependencies.
  [Home rows](DSA/Rows.lean) and [period cuts](DSA/Periods.lean) each cost
  at most $1/S$ per slot. The [release construction](DSA/ReserveTrialRelease.lean)
  identifies the portions of gaps available for transfers.
  [HomeCells](DSA/HomeCells.lean) bounds failed cell assignments by
  $2\beta$ per slot, by charging the two extreme atoms of each cell.
* [Machine bounds](DSA/Machine.lean) show that cleaning up work tapes
  preserves the parameter dependence and polynomial degree.
  [The binary encoding](DSA/Encoding.lean) specifies the unrestricted
  target, including integral output on integral instances.
  [Peak computation](DSA/PeakMachine.lean) and the [placement checker](DSA/Check.lean)
  have polynomial-time multitape machine proofs.
  [Padding](DSA/SweepPadding.lean) and [the tape sweep](DSA/SweepTapeCost.lean)
  give a uniform machine for prepared records with the accuracy parameter
  as input. The output encodes the exact witness of the abstract sweep.
  [Trial preparation](DSA/SweepCompression.lean) connects the compressor
  to the object list used on tape.
  [The final pass](DSA/Finish.lean) detects integral heights, rounds
  the addresses and preserves the guarantee in polynomial bit time.

## Queues and small requests

* The [ordered cover](DSA/QueueCover.lean) uses a variant of the common-slot
  lemma. It extracts longest containment chains, groups the chains by dyadic
  length and shifts demands along each chain. For $N$ labels and $Q\ge 2$,
  at most $N/Q$ labels are omitted and at most
  $2Q(1+\lfloor\log_2 N\rfloor)$ keys suffice. The suppliers are distinct.
  [The rational error bound](DSA/QueueCommon.lean) gives the common-slot
  lemma with the manuscript’s constants and both endpoint origins.

* [Queue recovery](DSA/QueueTransfer.lean) transfers a solution from
  at most $n^2$ requests for the integer input. The [label bound](DSA/QueueCount.lean)
  is polynomial under the class and peak estimates of Theorem 2.

* [Theorem 4](DSA/QueueTape.lean) combines the integer reduction
  and the queue construction. It returns an integer instance, its queue
  labels and a recovery algorithm on deterministic binary tapes. The two
  machines run in polynomial time in the binary input length and $d$.
  The total ratio is $\alpha(1+\varepsilon)$
  when given an $\alpha$-approximate solution.

* The [exceptional block estimate](DSA/SmallExceptions.lean) in the
  denominator argument for Theorem 5 follows from a [finite Fourier
  estimate](DSA/SmallSieve.lean) and [product counts](DSA/SmallProducts.lean).

* [Sharper small-request packing](DSA/SmallTheorem.lean) gives Theorem 5's
  rational solution. For peak $L$, maximum request height $h$, and
  $r=1+\lfloor\log_2(L/h)\rfloor$, the excess satisfies
  $E^{11}\le (10^{27})^{11} h^3 r^{12} L^8$.

* [Three request heights](DSA/SmallThreeMachine.lean) gives a separate
  polynomial-time bound for heights one, two and three.
  The [central-slot extension](DSA/SmallThreeCentral.lean) imposes
  the height restriction only outside the given slot. For peak $L\ge1$
  it achieves excess $O(\sqrt{L\log(2L)})$ in polynomial bit time.

* [Pointwise boxing lower bound](DSA/JoinBoxLow.lean) constructs
  arbitrarily large unit instances at every box capacity $b\ge 2$.
  Any assignment with maximum excess $D$ at peak $K$ satisfies
  $K\lfloor\log_2(2K)\rfloor\le 6(48bD)^2$. The [matching upper bound](DSA/JoinBoxUpper.lean)
  gives excess of order at most $\sqrt{K\log(2K)}$ for each fixed $b$.

* [Even-grid obstruction](DSA/JoinGridBound.lean) gives matching bounds
  up to absolute constants for the excess in a family of joined pairs
  constrained to even bottoms.

## Searches

* [Minimum queue partition](DSA/QueueMinimum.lean) labels the requests
  below a given cutoff in polynomial bit time. Its number of labels equals
  the sum, over the heights, of the longest strict containment chain lengths.
  Every compatible labeling needs at least this many labels.

* [Prefix rounding](DSA/BatchPrefix.lean) assigns each batch to a
  positive destination. Every prefix count at each destination
  changes by less than one. The proof uses [Hall's theorem](DSA/BatchMatching.lean)
  on [unit intervals](DSA/BatchBins.lean) of fractional mass.

* [Batch placement](DSA/BatchPlacement.lean) uses real comparison rectangles.
  After [redirection and rounding](DSA/BatchRoute.lean), every batch can
  keep a fixed address and the height is at most $(1+3a)(H+Z)$.

* [Consecutive batches](DSA/BatchSearch.lean) gives a rational packing of
  height at most $(1+5a)F(M,a)$ for any given queue labels on the small
  requests. [The benchmark](DSA/BatchBenchmark.lean) is the infimum over
  all finite comparisons. The number of extensions is at most
  $2^{2709D(1+\lfloor\log_2 D\rfloor)} n$ for $D=\lceil QM/a^2\rceil$.
  [`DSA.batch_search_on_tapes`](DSA/BatchTape.lean) proves the bit cost
  $2^{O(D\log(2D))} L^{O(1)}$ including preparation and recovery.

* The [contact test](DSA/ContactTheorem.lean) gives ratio $1+11a$
  under the stated width and LP hypotheses. [Arrival slots](DSA/ContactSlots.lean)
  suffice. Each retained request goes to the cell containing the bottom
  of its dilated envelope. The [cell load estimate](DSA/ContactLoad.lean)
  pays for the last request in the cell.

* [Recovery after batch search](DSA/FastQueue.lean) normalizes the
  actual peak of the computed queue instance. For each positive $M$,
  if the benchmark condition holds at $a=\varepsilon/128$, the
  recovered packing is a $(1+\varepsilon)$-approximation.

* [Fast queue search](DSA/BatchTapeFast.lean) composes the queue
  reduction with batch search on the original binary input.

* [Two slots and weighted changes](DSA/ChangeMain.lean) give the
  fractional benchmark for batch search. The
  [three-group case](DSA/ChangeThree.lean) and
  [disjoint intersections](DSA/ChangeDisjoint.lean) are also verified.
  The [intersection parameter](DSA/ChangePairCount.lean) is computed
  in [polynomial bit time](DSA/ChangePairsTime.lean). It suffices to
  consider pairs of arrival times and solve an interval hitting problem
  for each pair.

* [The exact price of a change](DSA/ChangeExact.lean),
  [four groups](DSA/ChangeFourPath.lean) and
  [two opposing fronts](DSA/ChangeTwoFronts.lean) formalize the limits
  on retaining orders, addresses and indices.

* [Propagation of endpoints](DSA/Propagation.lean) bounds the cost of
  setting aside a layer, the total number of fixed positions and the
  number of shallow pieces. The [real endpoint version](DSA/PropagationReal.lean)
  proves the bound $J^j$ before rounding, by ranking all distinct cuts.
  The [pivot test](DSA/PivotTest.lean)
  implies the partition hypothesis in every feasible packing.
  The [greedy slot selection](DSA/PivotOptimal.lean) uses a minimum
  number of slots. It scans starts in decreasing order and selects
  a slot when the first remaining gap would have excessive peak.

* [Testing the original input](DSA/PivotTape.lean) implements the
  complete pivot test in polynomial bit time after the parameters are
  given. It handles duplicate records and half-open intervals.

* [Bounded reuse](DSA/ProjectTape.lean) gives an algorithm with bit
  complexity $2^{(2qd)^{O(q)}} L^{O(1)}$. It requires no partition,
  comparison packing or list of exceptions on the input. The guarantee
  applies to every packing satisfying the [hypothesis](DSA/ProjectHypothesis.lean).
  The [input test](DSA/PivotTape.lean) suffices for approximation
  against the unrestricted optimum.

* [State count lower bound](DSA/BruteLimit.lean) gives at least
  $2^{2^{d(1+\lfloor\log_2 d\rfloor)}}$ distinct states on the first
  trial of the existing sweep for a family of singly exponential
  input length. The count is taken just before the last arrival,
  since the final transition discards completed assignments.

## Joining requests

* [The exact double-cover bound](DSA/Hardness/JoinParityExact.lean)
  gives $q-\nu\le\lfloor s/4\rfloor$ when the cover uses $s$ rows
  exactly once. Rows used zero or two times are allowed. The parity
  family attains this bound and $\lfloor m/4\rfloor$ for every list
  length $m$.

* [Joining at minimum height](DSA/Hardness/JoinNoPower.lean) rules
  out all three proposed local laws for every positive power saving,
  including a polynomial factor in the number of queues.
  [The single-slot family](DSA/Hardness/JoinShortQueues.lean) also
  requires more than $n^{1/3}/(24576\lceil\log_2 n\rceil)$ central
  queues for $n>2^{128}$.

* [Width on outputs of the queue reduction](DSA/Hardness/WireQueueObstruction.lean)
  assumes $\mathrm{NP}\not\subseteq\mathrm{QP}$. For every polynomial
  bound on $M$ in terms of $d$, there is one instance fitting at its
  peak for which every positive width up to that bound fails on the
  same queue output. The [search](DSA/Hardness/WireQueueLoop.lean)
  tries all candidate widths and [tests the restored addresses](DSA/Hardness/WireQueueBridge.lean).
  Its [running time](DSA/Hardness/WireQueueCost.lean) includes the
  common budget and every trial.

* [Pair benchmarks](DSA/JoinLower.lean) compare the computed lower
  and upper bounds to the unrestricted optimum.

* [Reduction to one queue](DSA/JoinPairTheorem.lean) and
  [adding one unit](DSA/JoinIntegerTheorem.lean) give single-exponential
  algorithms conditional on their respective local joining laws. The
  [costly-join certificate](DSA/JoinWitness.lean) and the two computed
  benchmarks do not assume those laws.

* [Intermediate sweeps](DSA/JoinSplitTape.lean) compute optimal
  placements for the splitting sequence. The
  [joining implications](DSA/JoinPowerLaw.lean) allow arbitrary
  real exponents and positive real power savings.

* [Auditing the joining sequence](DSA/JoinTrailTape.lean) implements
  the exhaustive option. An empty list of flags certifies the
  comparison of the two optima. Every flag describes a single costly
  join with its queue, scale, two exponent tables and exact optima.
  The [time bound](DSA/JoinTrailAudit.lean) applies to the complete
  traversal. The [original-input certificate](DSA/JoinOriginal.lean)
  includes the approximation loss in lifting the solution back to the
  original requests.

* [Joining identical lifetimes](DSA/JoinUpper.lean) proves the unconditional
  estimate for disjoint groups of arbitrary cardinality. With $K$ the peak,
  $s$ the maximum height of a changed group and
  $k=\lfloor\log_2(K/s)\rfloor$, the increase in optimum lies between zero and
  $C K(1+\lfloor\log_2(k+1)\rfloor)/(k+1)$ for an absolute constant $C$.
  The [single-pair example](DSA/JoinExample.lean) has peak four both
  before and after the join. Its optimum increases from four to five.

* [Alternating rows](DSA/JoinAlternating.lean) gives height $H+p+m+1$.
  The balancing step uses a [finite Tucker lemma](DSA/JoinTucker.lean)
  and a [cone labeling](DSA/JoinBalance.lean) proved here.

* [Persistent pairs and triples](DSA/JoinPersistent.lean) prove the
  lower bound $ab/(3(a+b))$ for the grid family. At peak $q^2$ the
  cost of joining is at least $q/6$ when $6$ divides $q$.
  The [sharp array estimate](DSA/JoinSharpGrid.lean) places the
  increase between $\min(a,b)/6$ and $9\min(a,b)$ for the stated
  divisibility conditions. [Power savings](DSA/JoinPowerLimit.lean)
  with exponent greater than $1/2$ are impossible in either joining law.

* [Shortest pairs](DSA/JoinShortest.lean) gives an instance for each
  $n>2^{128}$ with optimum and peak $n$ before joining. Joining shortest
  pairs in one queue raises the optimum by $E$ with $n<2^{37} E^3$.

* [Removing whole groups in rows](DSA/JoinRowLimit.lean) can require
  a loss of order $1/\log(2B)$ when surviving components have size at
  most $B$. [Depth residues](DSA/JoinResidues.lean) give the matching order.

* [One common slot](DSA/JoinOneSlot.lean) gives height $L+4w+5B$,
  with $w=B(1+\lfloor\sqrt{L/B}\rfloor)$. The
  [outside-height refinement](DSA/JoinOutside.lean) bounds the
  excess using just the tallest request outside the common slot.

* [Integral common-slot packing](DSA/JoinOddRows.lean) gives height
  $L+3$ when the requests on both outside sides have height two.

* [Central-slot packing](DSA/JoinPivotTape.lean), its
  [queue refinement](DSA/JoinEndpointTape.lean) and the
  [integral height-two case](DSA/JoinOddTape.lean) include polynomial
  bit-time algorithms. The last construction attains $L+3$.

* The laminar-side algorithm covers both the
  [left](DSA/JoinLaminarTape.lean) and [right](DSA/JoinLaminarReverse.lean)
  cases, including reversal of half-open endpoints.

* [Outside the central slot](DSA/JoinOutsideTape.lean) proves the
  polynomial-time additive bound, including the case with no
  positive outside height. [Choosing the slot](DSA/JoinBestSlot.lean)
  minimizes the tallest outside request over all times in polynomial bit
  time. The candidates are zero and the start times.
* [Tall requests](DSA/JoinTall.lean) bound the cost of joining if all
  resulting requests taller than $K^{1-\xi}$ meet one slot. For peak
  $K\ge 1$ and $0<\xi\le 1$, the increase in optimum is at most
  $10^{28} K^{1-3\xi/11}(1+\lfloor\log_2 K\rfloor)^{12/11}$.

## RAM implementation

* The [binary RAM](DSA/RAM.lean) executes a fixed finite program on
  signed integers. Its [bit accounting](DSA/RAMCost.lean) includes
  addresses, input, output and arithmetic results. Multiplication,
  division and remainder pay an additional squared logarithm.

* [Compilation](DSA/RAMRun.lean) translates loops and branches to
  the finite RAM instruction array with a time bound that includes
  jump addresses. [Endpoint routing](DSA/RAMEndpointOrder.lean)
  restores sorted rank records to input order by indirect stores
  followed by a scan.

* [Shared dyadic unit](DSA/NearSolution.lean) proves the output guarantee of
  Theorem 3 and a linear bound in $n$ on the number of candidate extensions
  for fixed accuracy. A [common endpoint order](DSA/NearRank.lean) preserves
  ties. The [precision reduction](DSA/NearLift.lean) incurs at most
  $\varepsilon\,\mathrm{OPT}/8$ additive loss. [Exact search and
  recovery](DSA/NearSearch.lean) use Theorem 2 at $1/(4d)$. One signed
  exponent suffices and each address in those units is at most $64n^2d$.

* The [scale program](DSA/RAMLevelCost.lean) computes the dyadic
  order using integer division and bit length. The
  [height program](DSA/RAMRoundProgram.lean) compares the exponent
  to the numerator length before performing a left shift, which
  is charged for its operands and its result. The
  [aggregate cost](DSA/RAMHeightCost.lean) covers all the calls
  at this exponent. [Comparator calls](DSA/RAMSortCost.lean) are
  charged over a sorting network of depth quadratic in the bit
  length of the number of records. [Tied ranks](DSA/RAMRanks.lean)
  use one scan of the sorted endpoints.

* [Height preprocessing on the RAM](DSA/HeightRAMTime.lean) reads
  the two words of the accuracy and all height pairs. A single
  11-register program writes the exponent and all rounded integers.
  For an input of bit length $L$, its running time is at most
  $C(1+\mathrm{size}(d))^3 L(2+\lfloor\log_2 L\rfloor)^3$.

* [Sorting passes](DSA/RAMWidths.lean) implement the odd-even
  merging network. Each scan charges the two keys at a comparator
  to their actual binary lengths. The proof covers all loop tests,
  index updates and indirect memory accesses.

* [Endpoint preprocessing on the RAM](DSA/RAMEndpointTime.lean)
  composes two fixed programs. The first sorts the labels, skips
  padding and emits pairs of labels and ranks. The second restores
  input order. For $B$ bits of unpadded signed endpoint data the
  combined time is $O((B+1)(2+\lfloor\log_2(B+1)\rfloor)^5)$.
  [The padding](DSA/RAMSortLength.lean) fits in $10(B+1)$ bits.

* [Peak and normalization](DSA/PeakRAM.lean) scan a chronological
  event stream, find the common denominator and mark exactly the
  tiny requests. The compact version takes at most
  $C d^{23}(n+1)(\mathrm{size}(n)+1)^3$ bit time with the reduction
  parameters supplied by the [parameter generator](DSA/PeakRAMCompact.lean).

* [Weighted grouping](DSA/GroupRoot.lean) works on the ranked time
  axis. On a horizon of $N$ slots it processes at most
  $4n\,\mathrm{size}(N+1)$ records, counting each pending label
  twice and each inherited label with a changing activity once.
  A [single cut](DSA/GroupPivot.lean) suffices. If the total weight
  of old changes is below $\tau$, bisect the range. Otherwise split
  at the first event reaching $3\tau/4$. The next cut on either
  branch is then a bisection. The result satisfies the original
  compression guarantee for all choices of destinations.

* [Stable radix sorting](DSA/VectorSort.lean), the
  [first-fit pass](DSA/GroupScan.lean), [binary search for a weight
  threshold](DSA/GroupDecide.lean) and [midpoint arithmetic](DSA/GroupGrid.lean)
  are verified subroutines for the weighted grouping.

* [The weighted cut](DSA/GroupCutRAM.lean) scans the changes once per
  bit of the scaled horizon. [Row assignment](DSA/GroupStackRAM.lean)
  implements the reservation and first-fit rules for a whole cohort.
  [Pending](DSA/GroupFork.lean) and [inherited](DSA/GroupOldRoutes.lean)
  requests use separate stable scans for the two child ranges.

* [The compiled cohort procedure](DSA/GroupCohortRAM.lean) returns the
  same individual and group order as the mathematical procedure.
  [Child histories](DSA/GroupSendRAM.lean) keep one persistent mass
  per row and a list of changing labels.

* [One complete grouping call](DSA/GroupRamNode.lean) connects the
  cut, classification, placement and the two child histories in a
  single RAM block. [Its cost](DSA/GroupRamPrice.lean) is bounded by
  the number of input records plus one, times an explicit factor
  depending on the row bound and the word sizes.

* [The depth-first RAM traversal](DSA/GroupDFS.lean) implements the
  full recursion on initialized, scaled records. The stack stores only
  the two active lists, five scalar fields and the row masses for each
  pending call. Its [time bound](DSA/GroupTariff.lean) also charges for
  empty children. The result records the groups, residual requests and
  their rows in the order specified by `Grouping.compute`.

* [Median and inherited marks](DSA/BoxRAMMarkProgram.lean),
  [alternating strips](DSA/BoxRAMProgram.lean) and the
  [row offset sweep](DSA/BoxRAMRecovery.lean) are RAM programs for
  the unit boxing procedure.

* [Input processing](DSA/PeakRAMOrder.lean) covers the compact stream
  and the full ranked integer solver. For the [unit boxing
  subroutines](DSA/BoxRAMAggregate.lean), the bound sums the costs of
  the compiled calls on prepared inputs.
  The [unit controller](DSA/BoxRAMUnitKernel.lean) accounts for data
  preparation, stack frames and scheduling. The [recovery kernel](DSA/BoxReturnKernel.lean)
  sorts the labels stably, filters the bands and writes triples of label,
  group number and offset.

* [The ordinary box catalogue](DSA/GroupCohortRAMOrdinary.lean) builds
  consecutive box numbers, endpoints and exact offsets. Given a complete
  box catalogue, [nominal assembly and recovery](DSA/PeakRAMNominalSolve.lean)
  connect the solver input to the integer optimum and the final addresses.

* [Decoding the integer solution](DSA/PeakRAMRestore.lean) includes
  the exact final floor. It uses a valid layout with an enumeration,
  host indices and encoded offsets. The [grouping theorem](DSA/PeakRAMRestoreRoot.lean)
  supplies compression on the tiny subinstance and lifts it to the
  original normalized instance.
  [The multilevel computation](DSA/GroupCohortRAMAuxMulti.lean) builds
  the auxiliary boxes. The [service routine](DSA/GroupService.lean)
  scatters the results and the [time proof](DSA/GroupKernelTime.lean)
  covers the entire reduction.

* [Exact integer sweep](DSA/ExactRAMBack.lean) encodes the active
  bottoms and attained capacity in one state. The minimum reachable
  final state and a single predecessor for each reachable state
  suffice for optimal reconstruction.

* [Exact search on the RAM](DSA/ExactRAMReverse.lean) verifies the
  forward table scan and reverse reconstruction for an active-row
  representation. Its states store a running upper bound in the high
  digit, so selecting the least reachable final state minimizes height.

* [Exact integer solver](DSA/ExactRAM.lean) gives one RAM program
  for a sorted event stream with departures before arrivals at ties
  and peak bound $K$. Its bit time and memory at every prefix are
  bounded by $c\,2^{14(K+1)(\mathrm{size}(K)+1)}(n+1)(\mathrm{size}(n)+1)^3$.
  It returns optimal integer bottoms in input order.

* [Ranked integer optimization](DSA/PeakRAMOrderInteger.lean) starts
  with the two rank arrays and the integer heights. It sorts events,
  computes the peak, prepares the sweep input and recovers optimal
  integer addresses. [Compact preprocessing](DSA/PeakRAMOrderTime.lean)
  also constructs the reduction parameters on the RAM.

[The complete RAM reduction](DSA/GroupKernel.lean) takes the
multilevel procedure as a parameter. [`RAM.reduction_correct`](DSA/NearRAM.lean)
supplies this procedure, including the unit algorithm and its recovery
pass. [`DSA.ram_storage_allocation`](DSA/NearRAM.lean) has only the
input and accuracy conditions of Theorem 3.

## Scope

Theorems 1, 2, 4 and 5 use the deterministic multitape bit model.
Theorem 3 uses the serial binary RAM described above. The combined draft
excludes an unrestricted singly exponential scheme under the
Satisfiability Hypothesis. The [bounded-error results](DSA/Hardness/WireRandomized.lean)
use the corresponding randomized hypothesis. The sweep lower bound concerns
that specific algorithm. The [joining counterexample](DSA/Hardness/JoinNoPower.lean)
rules out all three proposed local bounds for every positive power saving.
The implications for faster unrestricted search retain their stated hypotheses.
