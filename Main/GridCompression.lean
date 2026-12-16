import Main.CoverFree
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Disjunctive grid compression (paper §5.3, Theorem 4)

**Idea.** We want "at most k of the n inputs are true". Then few columns are occupied, so we copy
them into a small number of slots and only check "at most k" on the slots.

**The pieces.**
* `x : Fin n`, an input. Its column is `col x`. We use a single row, so different inputs have
  different columns.
* `j : J`, a column. `p : P`, a slot. Column `j` may only use the slots in `H j`.
* `inner`, an encoding of "at most k" on the slots.

**Auxiliary variables.**
* `c j`: column j is occupied.
* `L p`: slot p is used.
* `ov p`: slot p is overloaded, i.e. several occupied columns could use it.

**The four rules** (numbered as in the paper), plus (6), "at most k slots are used":
* (7)  a true input makes its column occupied;
* (11) a true input uses one of the slots allowed for its column;
* (12) if a slot is not overloaded, at most one occupied column may use it;
* (13) a used slot is not overloaded.

**Disjunctive switching** is rule (11): one clause "slot p₁ or slot p₂ or ..." per input, without
recording which slot was chosen. This is why each input costs only 2 clauses, (7) and (11).
Rules (12) and (13) prevent two columns from sharing a slot.

**Plan of the file.**
1. `DgcRules`: the four rules, as ordinary mathematics.
2. `dgcFormula`: the same rules, as clauses.
3. T7: both say the same thing. After this, no proof looks at clauses.
4. T8, T10, T11(a): the rules are correct, so the formula encodes "at most k".
5. T11(b): the case k = 2, `atMost2Encoding`.
6. T12: its size.
-/

open Sum (inl inr)

/-! ## 1. The rules -/

/-- The four rules, for given values of the inputs `τ` and of the auxiliaries `c`, `L`, `ov`. -/
structure DgcRules {n : Nat} {J P : Type} (H : J → Finset P) (col : Fin n → J)
    (τ : Fin n → Bool) (c : J → Bool) (L ov : P → Bool) : Prop where
  /-- (7) A true input makes its column occupied. -/
  occupied : ∀ x, τ x = true → c (col x) = true
  /-- (11) A true input uses one of the slots allowed for its column. -/
  usesSlot : ∀ x, τ x = true → ∃ p ∈ H (col x), L p = true
  /-- (12) If slot p is not overloaded, two occupied columns allowed to use p are equal. -/
  noSharing : ∀ p, ov p = false →
    ∀ j j', p ∈ H j → p ∈ H j' → c j = true → c j' = true → j = j'
  /-- (13) A used slot is not overloaded. -/
  notOverloaded : ∀ p, L p = true → ov p = false

/-! ## 2. The formula -/

section Formula

variable {n : Nat} {J P W : Type}

/-- All auxiliary variables, side by side: one `c` per column, one `L` and one `ov` per slot,
and the auxiliaries `W` of the inner encoding. -/
abbrev DgcAux (J P W : Type) := J ⊕ (P ⊕ (P ⊕ W))

-- Readable names for the variables of the formula. `inl` and `inr` only say where each kind of
-- variable sits in the big sum `Fin n ⊕ (J ⊕ (P ⊕ (P ⊕ W)))`.
abbrev xVar (x : Fin n) : Fin n ⊕ DgcAux J P W := inl x
abbrev cVar (j : J) : Fin n ⊕ DgcAux J P W := inr (inl j)
abbrev LVar (p : P) : Fin n ⊕ DgcAux J P W := inr (inr (inl p))
abbrev ovVar (p : P) : Fin n ⊕ DgcAux J P W := inr (inr (inr (inl p)))
abbrev wVar (w : W) : Fin n ⊕ DgcAux J P W := inr (inr (inr (inr w)))

/-- (7) For each input x: `¬x ∨ c (col x)`. -/
def occupiedClauses (col : Fin n → J) : CNF (Fin n ⊕ DgcAux J P W) :=
  (List.finRange n).map fun x => [Lit.neg (xVar x), Lit.pos (cVar (col x))]

/-- (11) For each input x: `¬x ∨ L p₁ ∨ L p₂ ∨ ...`, where p₁, p₂, ... are the slots allowed for
its column. -/
noncomputable def usesSlotClauses (H : J → Finset P) (col : Fin n → J) :
    CNF (Fin n ⊕ DgcAux J P W) :=
  (List.finRange n).map fun x =>
    Lit.neg (xVar x) :: (H (col x)).toList.map fun p => Lit.pos (LVar p)

/-- (12) For each slot p, and each set s = {j, j'} of two columns allowed to use p:
`ov p ∨ ¬c j ∨ ¬c j'`. -/
noncomputable def noSharingClauses [Fintype J] [Fintype P] [DecidableEq P] (H : J → Finset P) :
    CNF (Fin n ⊕ DgcAux J P W) :=
  (Finset.univ : Finset P).toList.flatMap fun p =>
    (Finset.powersetCard 2 (Finset.univ.filter fun j => p ∈ H j)).toList.map fun s =>
      Lit.pos (ovVar p) :: s.toList.map fun j => Lit.neg (cVar j)

/-- (13) For each slot p: `¬L p ∨ ¬ov p`. -/
noncomputable def notOverloadedClauses [Fintype P] : CNF (Fin n ⊕ DgcAux J P W) :=
  (Finset.univ : Finset P).toList.map fun p => [Lit.neg (LVar p), Lit.neg (ovVar p)]

/-- (6) The inner encoding, renamed so that its inputs are the variables `L p`. -/
def innerClauses (inner : CNF (P ⊕ W)) : CNF (Fin n ⊕ DgcAux J P W) :=
  inner.rename (Sum.elim LVar wVar)

/-- The whole formula: all the groups one after the other. -/
noncomputable def dgcFormula [Fintype J] [Fintype P] [DecidableEq P]
    (H : J → Finset P) (col : Fin n → J) (inner : CNF (P ⊕ W)) : CNF (Fin n ⊕ DgcAux J P W) :=
  occupiedClauses col ++ usesSlotClauses H col ++ noSharingClauses H ++ notOverloadedClauses
    ++ innerClauses inner

end Formula

section Correctness

variable {n : Nat} {J P W : Type} [Fintype J] [Fintype P] [DecidableEq P]

/-! ## 3. The formula says exactly the rules -/

/-- T7. The formula is true if and only if the four rules hold and the inner formula is true.
The nested `Sum.elim` glues the values of all the variables into one assignment. -/
theorem dgcFormula_eval (H : J → Finset P) (col : Fin n → J) (inner : CNF (P ⊕ W))
    (τ : Fin n → Bool) (c : J → Bool) (L ov : P → Bool) (w : W → Bool) :
    (dgcFormula H col inner).eval
        (Sum.elim τ (Sum.elim c (Sum.elim L (Sum.elim ov w)))) = true ↔
      DgcRules H col τ c L ov ∧ inner.eval (Sum.elim L w) = true := sorry

/-! ## 4. The rules are correct -/

/-- T8, soundness (paper Lemma 17). If the rules hold and at most k slots are used, then at most
k inputs are true. In short: a bad input is never accepted. -/
theorem dgc_sound {k : Nat} (H : J → Finset P) (col : Fin n → J)
    (hcol : Function.Injective col) (τ : Fin n → Bool) (c : J → Bool) (L ov : P → Bool)
    (rules : DgcRules H col τ c L ov) (hL : AtMostK k L) : AtMostK k τ := sorry

/-- T10, completeness (paper Lemma 18). If at most k inputs are true, we can choose c, L and ov
so that the rules hold and at most k slots are used. In short: a good input is never rejected.
Uses the private slots of T9. -/
theorem dgc_complete {k : Nat} (hk : 1 ≤ k) (H : J → Finset P) (hH : CoverFree (k-1) H)
    (col : Fin n → J) (τ : Fin n → Bool) (hτ : AtMostK k τ) :
    ∃ (c : J → Bool) (L ov : P → Bool), DgcRules H col τ c L ov ∧ AtMostK k L := sorry

/-- T11(a). T7, T8 and T10 together: if `inner` encodes "at most k" on the slots, then
`dgcFormula` encodes "at most k" on the inputs. -/
theorem dgcEncodes {k : Nat} (hk : 1 ≤ k) (H : J → Finset P) (hH : CoverFree (k-1) H)
    (col : Fin n → J) (hcol : Function.Injective col) (inner : CNF (P ⊕ W))
    (hinner : Encodes inner (AtMostK (X := P) k)) :
    Encodes (dgcFormula H col inner) (AtMostK (X := Fin n) k) := sorry

/-- The formula and its correctness proof, packaged as an `Encoding`. -/
noncomputable def dgcEncoding {k : Nat} (hk : 1 ≤ k) (H : J → Finset P)
    (hH : CoverFree (k-1) H) (col : Fin n → J) (hcol : Function.Injective col)
    (inner : Encoding (AtMostK (X := P) k)) : Encoding (AtMostK (X := Fin n) k) :=
  letI := inner.auxFintype
  ⟨DgcAux J P inner.Aux, dgcFormula H col inner.formula,
    dgcEncodes hk H hH col hcol inner.formula inner.encodes⟩

/-- T12(a). Exact number of clauses: 2 per input, rules (7) and (11); for each slot, one per pair
of columns allowed to use it, rule (12); one per slot, rule (13); and the inner encoding. -/
theorem dgcSize (H : J → Finset P) (col : Fin n → J) (inner : CNF (P ⊕ W)) :
    (dgcFormula H col inner).size =
      2*n + (∑ p : P, ((Finset.univ.filter fun j => p ∈ H j).card).choose 2)
        + Fintype.card P + inner.size := sorry

/-- T12(d). Number of auxiliaries: one `c` per column, one `L` and one `ov` per slot, and those
of the inner encoding. -/
theorem dgcAuxiliaries {k : Nat} (hk : 1 ≤ k) (H : J → Finset P) (hH : CoverFree (k-1) H)
    (col : Fin n → J) (hcol : Function.Injective col)
    (inner : Encoding (AtMostK (X := P) k)) :
    (dgcEncoding hk H hH col hcol inner).auxiliaries =
      Fintype.card J + 2 * Fintype.card P + inner.auxiliaries := sorry

end Correctness

/-! ## 5. The case k = 2: the encoding that Theorem 1 needs -/

/-- T11(b). **The result of these files**: an encoding of `AtMost2 n`, with no hypotheses left.
* There are `pairSize n` slots, and the columns are the pairs of slots.
* `col` gives each input its own pair; it exists by T6.
* The inner encoding is the naive one of T4, on the slots.
* `congruent` translates between `AtMost2` and `AtMostK 2`, using T3. -/
noncomputable def atMost2Encoding (n : Nat) : Encoding (AtMost2 n) :=
  let slots := pairSize n
  let col : Fin n ↪ Pair slots := Classical.choice (exists_pairEmb (pairSize_enough n))
  let inner : Encoding (AtMostK (X := Fin slots) 2) :=
    (naiveAM2 slots).congruent AtMost2_iff_AtMostK2
  let result : Encoding (AtMostK (X := Fin n) 2) :=
    dgcEncoding (by omega) (fun s : Pair slots => s.val) (pair_coverFree slots)
      col col.injective inner
  result.congruent fun τ => (AtMost2_iff_AtMostK2 τ).symm

/-! ## 6. Its size -/

/-- T12(b). A slot p belongs to l - 1 pairs: one for each other slot. -/
theorem pair_degree {l : Nat} (p : Fin l) :
    (Finset.univ.filter fun s : Pair l => p ∈ s.val).card = l - 1 := sorry

/-- `dgcSize` for our choices. With l slots: 2n + l·C(l-1, 2) + l + C(l, 3) clauses. -/
theorem atMost2Size (n : Nat) :
    (atMost2Encoding n).formula.size =
      2*n + pairSize n * (pairSize n - 1).choose 2 + pairSize n + (pairSize n).choose 3 := sorry

/-- `dgcAuxiliaries` for our choices. With l slots: C(l, 2) + 2l auxiliaries. -/
theorem atMost2Auxiliaries (n : Nat) :
    (atMost2Encoding n).auxiliaries = (pairSize n).choose 2 + 2 * pairSize n := sorry

/-- T12(e). **What `Theorem1` needs to know about `E2`**: for p inputs, at most a constant times
p² clauses and auxiliaries. In Theorem 1, p is about the sixth root of n, so p² is of the order
of `cbrt n`. (The paper proof gives c = 13 and d = 4.) -/
theorem atMost2Bound : ∃ c d : Nat, ∀ p, 2 ≤ p →
    (atMost2Encoding p).formula.size ≤ c*p*p ∧
      (atMost2Encoding p).auxiliaries ≤ d*p*p := sorry
