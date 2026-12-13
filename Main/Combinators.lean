import Main.Main
import Mathlib.Data.Fintype.Sum

open Sum (inl inr)

-- this is specific case where both have same input set
def fConj (f1 : (V -> Bool) -> Prop) (f2 : (V -> Bool) -> Prop) : (V -> Bool) -> Prop :=
  fun α => f1 α ∧ f2 α

def ConjunctionCombinator {f1 f2 : (V -> Bool) -> Prop} (E1 : Encoding f1) (E2 : Encoding f2) : Encoding (fConj f1 f2) :=
  letI := E1.auxFintype
  letI := E2.auxFintype
  ⟨E1.Aux ⊕ E2.Aux,
  E1.formula.rename (Sum.elim inl (inr∘inl)) ++ E2.formula.rename (Sum.elim inl (inr∘inr)),
  by
    unfold Encodes fConj
    intro tau
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨sigma1, hsigma1⟩ := (E1.encodes tau).mp h1
      obtain ⟨sigma2, hsigma2⟩ := (E2.encodes tau).mp h2
      refine ⟨Sum.elim sigma1 sigma2, ?_⟩
      rw [evalAppend, evalRename, evalRename, Bool.and_eq_true_iff]
      constructor
      · have h : (Sum.elim tau (Sum.elim sigma1 sigma2)) ∘
            (Sum.elim (inl : V → V ⊕ (E1.Aux ⊕ E2.Aux)) (inr ∘ inl))
            = Sum.elim tau sigma1 := by
          funext x; cases x <;> rfl
        rw [h]; exact hsigma1
      · have h : (Sum.elim tau (Sum.elim sigma1 sigma2)) ∘
            (Sum.elim (inl : V → V ⊕ (E1.Aux ⊕ E2.Aux)) (inr ∘ inr))
            = Sum.elim tau sigma2 := by
          funext x; cases x <;> rfl
        rw [h]; exact hsigma2
    · rintro ⟨sigma, hsigma⟩
      rw [evalAppend, evalRename, evalRename, Bool.and_eq_true_iff] at hsigma
      constructor
      · apply (E1.encodes tau).mpr
        refine ⟨sigma ∘ inl, ?_⟩
        have h : Sum.elim tau (sigma ∘ inl) =
            (Sum.elim tau sigma) ∘
              (Sum.elim (inl : V → V ⊕ (E1.Aux ⊕ E2.Aux)) (inr ∘ inl)) := by
          funext x; cases x <;> rfl
        rw [h]; exact hsigma.1
      · apply (E2.encodes tau).mpr
        refine ⟨sigma ∘ inr, ?_⟩
        have h : Sum.elim tau (sigma ∘ inr) =
            (Sum.elim tau sigma) ∘
              (Sum.elim (inl : V → V ⊕ (E1.Aux ⊕ E2.Aux)) (inr ∘ inr)) := by
          funext x; cases x <;> rfl
        rw [h]; exact hsigma.2
  ⟩
