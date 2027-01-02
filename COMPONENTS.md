## Implementation

The implementation is divided into smaller Turing machine components.
Each component performs a specific task and can be combined with
other components to build more complex machines.

Instead of defining one large Turing machine with all its states
and transitions, we decided to use a modular approach. This makes
the implementation easier to understand, reuse and prove correct.

### CSLib

We use the existing multi-tape Turing machine formalization from
CSLib as the basis of our implementation.

In particular, we use:

- `Turing.MultiTapeTM` to represent multi-tape Turing machines.
- `Turing.MultiTapeTM.ofTr` to construct machines from transition
  functions.
- `Turing.Action` to define the actions performed in each transition.
- `Turing.Cfg` to represent machine configurations.
- `seq` and `combine` to compose smaller Turing machines.
- `Relation.RelatesInSteps` to reason about machine executions.

The individual machines, their states, transition functions,
binary encoding and composition logic are defined as part of
our project.

## Tape Representation

Our Turing machines use an input tape, two work tapes and an
output tape.

- The input tape contains the unary input of length $n$.
- Work tape 0 stores the counter used to compute the remainder.
- Work tape 1 stores the current divisor candidate $q$.
- The output tape is used to indicate acceptance or rejection.

The numbers on the work tapes are represented in binary to avoid
using more space than necessary.

We use `Bool` as the tape alphabet, where `true` represents 1
and `false` represents 0. An empty cell is represented by `none`.

## Binary Encoding

The file `Binary.lean` contains two utility functions used to
represent natural numbers on the work tapes.

### toBits

The function `toBits` converts a natural number into a list of
Boolean values, starting with the least significant bit (LSB).

The conversion is done recursively using division and modulo by 2.

For example:

- `toBits 0 = []`
- `toBits 1 = [true]`
- `toBits 2 = [false, true]`
- `toBits 5 = [true, false, true]`

Zero is represented by an empty list.

### natToTape

The function `natToTape` converts the binary representation into
a tape represented by a function of type `ℤ → Option Bool`.

The LSB is placed at position 1, and the remaining bits are placed
at positions 0, -1, -2, and so on.

All other cells are empty.

This allows us to initialize work tapes with natural numbers and
reason about their contents in the correctness proofs.

These functions are encoding utilities used in the formalization.
They are not arithmetic operations executed directly by the
Turing machine.

## Turing Machine Components

Each component is implemented using a similar structure:

- An inductive type defining the states.
- Functions defining the tape movements and writing operations.
- A function defining the state transitions.
- A transition function combining these operations.
- A final Turing machine definition using `ofTr`.

This separates the different parts of a transition and makes
the behaviour of each machine easier to follow.

### Succ

The purpose of `TMsucc` is to increment a binary number by one.

The machine is parametrized by `t : Fin 2`, which allows us to
choose which work tape should be incremented.

It can therefore be reused both for incrementing the counter
on work tape 0 and for incrementing the divisor candidate on
work tape 1.

The machine works as follows:

1. Start at the LSB of the binary number.
2. If the current bit is 1, replace it with 0 and move left
   to propagate the carry.
3. If the current bit is 0 or the cell is empty, write 1.
4. Move right until an empty cell is reached.
5. Move one cell left to return to the LSB and halt.

The other work tape and the input tape remain unchanged.

For example, incrementing the binary number 111 results in 1000.

### CheckInput

The purpose of `TMcheckInput` is to check whether the end of
the input has been reached.

If the current input cell contains a symbol, the machine moves
the input head one position to the right and enters the state
`not_none`.

If the input cell is empty, the machine checks work tape 0:

- If work tape 0 is empty at the current head position, the
  machine enters `does_divide`.
- Otherwise, it enters `does_not_divide`.

This assumes that work tape 0 contains the current remainder
and that its head is positioned at the LSB.

An empty counter represents a remainder of zero, meaning that
$q$ divides $n$.

The machine does not modify either work tape.

### CompareQ

The purpose of `TMcompareQ` is to check whether the counter
on work tape 0 is equal to the divisor candidate on work tape 1.

Both tape heads are assumed to start at their respective LSBs.

The machine compares the binary digits while moving both tape
heads to the left.

If two different symbols are encountered, the numbers are
not equal. If both tapes reach an empty cell at the same time
without finding a difference, the numbers are equal.

After the comparison, both tape heads move back to their
initial positions.

The result is represented by one of the following states:

- `is_eq`: The counter is equal to $q$.
- `not_eq`: The counter is not equal to $q$.

The contents of both work tapes remain unchanged.

### ClearWorktape0

The purpose of `TMclearWorktape0` is to reset the counter
on work tape 0 to zero.

If the tape is already empty at the starting position, the
machine enters the halt state directly.

Otherwise, the machine first moves left towards the MSB.
Once it reaches the empty cell before the MSB, it changes
direction and starts erasing the binary digits.

After all digits have been erased, the tape head returns
to its initial position and the machine halts.

Work tape 1 and the input tape remain unchanged.

Since zero is represented by an empty tape, clearing work
tape 0 is equivalent to resetting the counter to zero.

### GoToInputStart

The purpose of `TMgoToInputStartt` is to reset the input head
to the beginning of the input.

The machine moves left while the current input cell contains
a symbol.

Once an empty cell is reached, it moves one position to the
right and halts.

This component is intended to be used before checking the
divisibility of the input with a new candidate $q$.

Neither work tape is modified.

### Pow2

The purpose of `TMpow2` is to check whether the number stored
on work tape 1 is a power of two.

A positive number is a power of two if its binary
representation contains exactly one bit set to 1.

The machine first moves towards the LSB and then scans the
binary representation towards the MSB.

Two states are used to keep track of the number of ones found:

- `scan_zero`: No bit set to 1 has been found yet.
- `scan_one`: Exactly one bit set to 1 has been found.

If a second bit set to 1 is encountered, the machine rejects.
If the end of the binary representation is reached after
finding exactly one such bit, the machine accepts.

Acceptance and rejection are represented by `true` and
`false` on the output tape.

The machine does not modify the contents of the work tapes.

The current implementation rejects an empty representation
but also accepts a nonempty representation containing only
zeros. This case needs to be corrected, since zero is not
a power of two.

## DivisibilityQN

The purpose of `TMdivisibilityQN` is to determine whether
the input length $n$ is divisible by a given number $q$.

Instead of performing division directly, we compute the
remainder by maintaining a binary counter on work tape 0.

The counter is incremented for each input symbol. Whenever
the counter becomes equal to $q$, it is reset to zero.

The intended invariant after processing $i$ input symbols is

$$
\text{counter} = i \bmod q.
$$

Once the entire input has been processed, the counter
should contain

$$
n \bmod q.
$$

If the counter is zero, then $q$ divides $n$.

### Composition of the Components

The divisibility machine is constructed in three stages.

#### TMsuccThenComp

We use CSLib's `seq` operation to combine `TMsucc 0`
and `TMcompareQ`.

The resulting machine first increments the counter on
work tape 0 and then compares it with $q$.

#### TMsuccToClear

We use `combine` to extend `TMsuccThenComp` with
`TMclearWorktape0`.

If the comparison reaches `is_eq`, the machine switches
to the clearing component and resets the counter.

If the comparison reaches `not_eq`, the clearing component
is skipped.

#### TMdivisibilityQN

Finally, we combine `TMsuccToClear` with `TMcheckInput`.

The machine starts by checking the current input symbol.

If another input symbol is available, the machine increments
the counter, compares it with $q$ and clears it if necessary.

It then returns to `TMcheckInput` and repeats the process.

When the end of the input is reached, the machine determines
whether $q$ divides $n$ based on the remaining counter value.

The states of the composed machines are represented using
sum types (`⊕`). This allows us to distinguish which component
is currently being executed.

### Initial Configuration

The function `TMdivisibilityQN_InitCfg` defines the initial
configuration of the divisibility machine.

Work tape 0 is initially empty, representing a counter of zero.
Work tape 1 is initialized with the binary representation of $q$
using `natToTape`.

Both work tape heads start at position 1, which corresponds
to the LSB position in our binary encoding.

The remaining configuration is taken from the standard
CSLib initial configuration.

## Overall Algorithm

The individual components are intended to be combined into
a machine that finds the smallest positive integer $q$
that does not divide the input length $n$.

The intended algorithm is:

1. Initialize the divisor candidate $q$.
2. Check whether $q$ divides $n$ using `TMdivisibilityQN`.
3. If $q$ divides $n$, increment $q$ using `TMsucc 1`.
4. Reset the input head using `TMgoToInputStartt`.
5. Repeat the divisibility check.
6. Once a nondivisor is found, use `TMpow2` to check whether
   it is a power of two.
7. Accept if it is a power of two and reject otherwise.

This follows the definition of the language based on the
least nondivisor of the input length.

`FAA2026/TM/LAM/LAM.lean` defines `TMlam` by combining the components.
The proof that `TMlam` decides LAM is still pending.

## Correctness Proofs

Besides implementing the machines, we started working on
their correctness proofs.

The goal is to connect the actual execution of each machine
with the mathematical operation it is supposed to perform.

### Succ Correctness

For the successor machine, we defined two configurations:

- `cfg0`: An initial configuration containing a binary number.
- `cfgH`: A halted configuration containing a binary number.

We also introduced `natToTape_head`, which states that the
LSB cell of the binary representation of a nonzero natural
number is not empty.

The theorem `succ_correct_zero_steps` establishes that the
initial configuration is reachable from itself in zero steps.

The main theorem, `succ_correct`, is intended to show that
if the successor machine starts with the binary representation
of $q$ and reaches a halted configuration, then work tape 0
contains the binary representation of $q+1$.

We use CSLib's `Relation.RelatesInSteps` to express the
execution of the machine over a given number of transitions.

This is a partial correctness statement because it describes
the result if the machine halts, rather than proving that
the machine always halts.

The main proof is still incomplete and contains `sorry`.

### Pow2 Correctness

For the power-of-two machine, we defined a utility configuration
`pow2Cfg` and three example configurations:

- `cfgZero`
- `cfgOne`
- `cfgEmpty`

The goal was to check the output of the machine on simple
binary representations using `runFrom`.

The theorem `pow2Cfg_output` was introduced to simplify
the proofs of these examples.

However, the current examples initialize work tape 0,
while `TMpow2` operates on work tape 1. The expected outputs
also need to be corrected to match the mathematical definition
of a power of two.

These examples therefore still need to be revised before
they can serve as correctness results.

### Remaining Correctness Proofs

The main remaining tasks are:

- Complete the correctness proof of the successor machine.
- Correct and extend the power-of-two examples.
- Prove that the comparison machine correctly compares
  the two binary representations.
- Prove that clearing work tape 0 correctly resets the counter.
- Prove that the divisibility machine maintains the
  modulo invariant.
- Prove termination and correctness of the complete machine.

The individual transition definitions describe how the
machines operate, but the general correctness properties
still need to be formally established.

## Time Complexity

To extend the formalization, we added time complexity bounds for each
Turing machine component. The bounds are based on the number of
transitions each machine needs to complete its task in the worst case.

Let $n$ be the length of the unary input and $k$ the length of the
binary representation of $q$.

### Component Time Complexity

- **InitQ:** Takes three transitions to halt, giving $O(1)$.

- **CheckInput:** Requires two transitions to check the current input
  symbol and halt. Therefore, its time complexity is $O(1)$.

- **Succ:** Increments a binary number by propagating the carry to
  the left and returning the tape head to the LSB. The upper bound
  is $2k+5$, giving $O(k)$.

- **CompareQ:** Compares the binary digits of two numbers and returns
  the tape heads to their initial positions. The proposed upper bound
  is $2k+3$, giving $O(k)$.

- **Pow2:** Traverses the binary representation to check whether it
  contains exactly one bit set to one. The upper bound is $2k+3$,
  giving $O(k)$.

- **GoToInputStart:** Moves the input head back to the beginning of
  the input. The upper bound is $n+2$, giving $O(n)$.

- **ClearWorktape0:** Traverses the binary representation and clears
  its contents. The upper bound is $2k+3$, giving $O(k)$.

### Summary of Time Bounds

| Component | Time Bound | Time Complexity |
| --- | --- | --- |
| InitQ | $3$ | $O(1)$ |
| CheckInput | $2$ | $O(1)$ |
| Succ | $2k+5$ | $O(k)$ |
| CompareQ | $2k+3$ | $O(k)$ |
| Pow2 | $2k+3$ | $O(k)$ |
| GoToInputStart | $n+2$ | $O(n)$ |
| ClearWorktape0 | $2k+3$ | $O(k)$ |
| DivisibilityQN | $n(6k+20)+2$ | $O(nk)$ |

### DivisibilityQN

The time bound for the divisibility machine is defined by combining
the bounds of `CheckInput`, `Succ`, `CompareQ` and `ClearWorktape0`,
including an additional constant for the composition overhead.

Since the machine processes the input symbol by symbol, the resulting
time complexity is $O(nk)$, or equivalently $O(n \log q)$.

### LAM

The bound in `TMlam_TimeBound` adds one initialization, one
divisibility check per candidate, one increment and input rewind between
checks, and one final power-of-two test.

The least nondivisor $q(n)$ is bounded by $O(\log n)$. Since the
machine checks successive candidates until it finds the least
nondivisor, the intended overall time complexity is

$$
O(n \log n \log \log n).
$$

The intended space complexity remains $O(\log \log n)$.

### Current State of the Formalization

For each component, we introduced a separate time-bound definition
and supporting lemmas describing its state transitions. We also
added arithmetic lemmas to establish the upper bounds under the
assumed traversal lengths.

`InitQ` has a proof of its three-step bound using CSLib's `runFrom`.
The LAM bound assumes the component step counts and the intended
sequence of calls. The full execution bound still needs a proof.

## Space Complexity
## Conclusion and Future Work
## References
