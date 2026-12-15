import Main.Main
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic

/-!
# "At most k variables are true"

Reading order: `AtMostK.lean` (this file), then `CoverFree.lean`, then `GridCompression.lean`.
T1, T2, ... are the exercises of the exercise sheet.

**Goal of the three files.** Build `atMost2Encoding : Encoding (AtMost2 n)`, the encoding that
`Theorem1_param` takes as its argument `E2`.

**This file** defines "at most k" by counting, for any k and any finite set of variables. The
definition `AtMost2` of `Main.lean` talks about triples of variables instead; T3 shows that the
two agree for k = 2.

**Notation.** `τ` (tau) and `σ` (sigma) are assignments: they give `true` or `false` to each
variable.
-/

open Sum (inl inr)

/-- The number of variables that `τ` makes true (written #τ on the exercise sheet). -/
def numTrue [Fintype X] (τ : X → Bool) : Nat :=
  (Finset.univ.filter (fun x => τ x = true)).card

/-- At most `k` variables are true. -/
def AtMostK (k : Nat) [Fintype X] (τ : X → Bool) : Prop := numTrue τ ≤ k

-- Example: among the variables 0, 1, 2, all are true except 1. So two are true.
example : numTrue (fun i : Fin 3 => i != 1) = 2 := by decide

/-!
## T1: counting lemmas

They compare two numbers of true variables by comparing the variables themselves.
Picture for (b) and (c): true `x` = guests, true `z` = rooms in use.
-/

/-- T1(a). If everything true in `τ` is also true in `σ`, then `σ` has at least as many true
variables. Only used in T2. -/
theorem numTrue_mono [Fintype X] {τ σ : X → Bool}
    (h : ∀ x, τ x = true → σ x = true) : numTrue τ ≤ numTrue σ := sorry

/-- T1(b). Each guest `x` gets a room `e x` in use (`hmap`), and two guests never share a room
(`hinj`). Then #guests ≤ #rooms. Used in T8. -/
theorem numTrue_le_of_injOn [Fintype X] [Fintype Z] {τ : X → Bool} {σ : Z → Bool} (e : X → Z)
    (hmap : ∀ x, τ x = true → σ (e x) = true)
    (hinj : ∀ x y, τ x = true → τ y = true → e x = e y → x = y) :
    numTrue τ ≤ numTrue σ := sorry

/-- T1(c). Every room in use is the room `π x` of some guest `x`. Then #rooms ≤ #guests.
Used in T10. -/
theorem numTrue_le_of_cover [Fintype X] [Fintype Z] {τ : X → Bool} {σ : Z → Bool} (π : X → Z)
    (hcov : ∀ z, σ z = true → ∃ x, τ x = true ∧ π x = z) :
    numTrue σ ≤ numTrue τ := sorry

/-!
## T2: downward closure

Switching variables off never breaks "at most k". The projection lemma asks for this property.
Needed for the clique encoding, not for Theorem 1.
-/

theorem AtMostK_downwardClosed [Fintype X] (k : Nat) :
    DownwardClosed (AtMostK (X := X) k) := sorry

theorem AtMost2_downwardClosed (n : Nat) : DownwardClosed (AtMost2 n) := sorry

/-!
## T3: the two definitions agree

`AMO` and `AtMost2` (pairs and triples) say the same as counting with k = 1 and k = 2.
This is what lets the result of these files plug into the multipartite encoding.
-/

/-- T3 for k = 1. Optional: a warm-up for k = 2. -/
theorem AMO_iff_AtMostK1 {n : Nat} (τ : Fin n → Bool) : AMO n τ ↔ AtMostK 1 τ := sorry

/-- T3 for k = 2. Used in T11(b). -/
theorem AtMost2_iff_AtMostK2 {n : Nat} (τ : Fin n → Bool) : AtMost2 n τ ↔ AtMostK 2 τ := sorry

/-!
## T4: the naive AtMost₂ encoding

For every triple i < j < k, one clause `¬i ∨ ¬j ∨ ¬k`: "these three are not all true". There are
no auxiliary variables. It has about n³/6 clauses, too many for n inputs, but fine for the few
slots of grid compression.
-/

def naiveAM2Formula {n : Nat} : CNF (Fin n ⊕ Empty) :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).flatMap fun j =>
      (List.finRange n).filterMap fun k =>
        if i < j ∧ j < k then
          some [Lit.neg (inl i), Lit.neg (inl j), Lit.neg (inl k)]
        else none

/-- T4, correctness. Same proof as `directEncodingEncodes`, with triples instead of pairs. -/
theorem naiveAM2Encodes (n : Nat) : Encodes (naiveAM2Formula (n := n)) (AtMost2 n) := sorry

def naiveAM2 (n : Nat) : Encoding (AtMost2 n) := ⟨Empty, naiveAM2Formula, naiveAM2Encodes n⟩

/-- T4, size: one clause per choice of 3 variables among n. -/
theorem naiveAM2Size (n : Nat) : (naiveAM2 n).formula.size = n.choose 3 := sorry
