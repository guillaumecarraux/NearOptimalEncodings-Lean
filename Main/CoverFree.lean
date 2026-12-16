import Main.AtMostK
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Sqrt

/-!
# Which slots may each column use?

Grid compression copies the few occupied columns into a small number of **slots**. Column `j` may
only use the slots in the set `H j`. This file is pure combinatorics about these sets: no
clauses, no assignments.

**What we want.** Whenever at most k columns are occupied, each of them has a **private slot**:
one that no other occupied column may use. `CoverFree` is the property of `H` that guarantees it.

**Our choice for k = 2.** Each column gets a different *pair* of slots. With 4 slots there are
6 pairs, so 6 columns:

    column   A     B     C     D     E     F
    slots   1,2   1,3   1,4   2,3   2,4   3,4

If only A and D are occupied, they both want slot 2, but slot 1 is private to A and slot 3 is
private to D.
-/

/-- No set `H j` is covered by the union of `r` other sets (paper §5.3).
`S` is the set of the other columns, and `S.biUnion H` is the union of their slots. -/
def CoverFree [DecidableEq P] (r : Nat) (H : J → Finset P) : Prop :=
  ∀ j (S : Finset J), j ∉ S → S.card ≤ r → ¬ (H j ⊆ S.biUnion H)

/-- The pairs of slots, when there are `l` slots: sets of exactly 2 elements of {0, ..., l-1}.
For `s : Pair l`, the set itself is `s.val`. -/
abbrev Pair (l : Nat) := {s : Finset (Fin l) // s.card = 2}

/-! ## T5: pairs are 1-cover-free -/

/-- T5(a). For r = 1, cover-free simply means: no set is empty, and no set is contained in
another one. -/
theorem coverFree_one_iff [DecidableEq P] (H : J → Finset P) :
    CoverFree 1 H ↔ (∀ j, (H j).Nonempty) ∧ ∀ j j', j ≠ j' → ¬ (H j ⊆ H j') := sorry

/-- T5(b). Pairs have this property. Here the columns *are* the pairs, so `H s` is `s` itself. -/
theorem pair_coverFree (l : Nat) : CoverFree 1 (fun s : Pair l => s.val) := sorry

/-! ## T6: a few slots are enough for many columns -/

/-- T6(a). There are "l choose 2" pairs of slots. -/
theorem card_pair (l : Nat) : Fintype.card (Pair l) = l.choose 2 := sorry

/-- The number of slots we use for `m` columns: about √(2m). -/
def pairSize (m : Nat) : Nat := Nat.sqrt (2*m) + 2

-- Example: 100 columns only need 16 slots.
example : pairSize 100 = 16 := by norm_num [pairSize, Nat.sqrt, Nat.sqrt.iter]

/-- T6(b). With `pairSize m` slots, there are at least `m` pairs. -/
theorem pairSize_enough (m : Nat) : m ≤ (pairSize m).choose 2 := sorry

/-- T6(c). So `m` columns can each receive a different pair. `A ↪ B` is the type of injective
maps from A to B, and `Nonempty` says that at least one exists. -/
theorem exists_pairEmb {m l : Nat} (h : m ≤ l.choose 2) : Nonempty (Fin m ↪ Pair l) := sorry

/-! ## T9: private slot -/

/-- T9 (paper eq. (15)). `O` is the set of occupied columns, at most `k` of them, and `j` is one
of them. Then `j` may use a slot `p` that no other occupied column `j'` may use.
This is the only place where cover-freeness is used. -/
theorem private_slot [DecidableEq P] {k : Nat} (hk : 1 ≤ k) {H : J → Finset P}
    (hH : CoverFree (k-1) H) (O : Finset J) (hO : O.card ≤ k) (j : J) (hj : j ∈ O) :
    ∃ p ∈ H j, ∀ j' ∈ O, j' ≠ j → p ∉ H j' := sorry
