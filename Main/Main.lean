import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Push

open Sum (inl inr)

inductive Lit (V : Type) : Type where
  | pos (v : V)
  | neg (v : V)

abbrev Clause (V : Type) := List (Lit V)
abbrev CNF (V : Type) := List (Clause V)

def CNF.size (f : CNF V) : Nat := List.length f

def Lit.eval (f : V → Bool) : Lit V → Bool :=
  fun v => match v with
  | pos p => f p
  | neg n => !(f n)

def Clause.eval (f : V → Bool) : Clause V → Bool :=
  fun c => List.any c (Lit.eval f)

def CNF.eval (f : V → Bool) : CNF V → Bool :=
  fun formula => List.all formula (Clause.eval f)

def Lit.rename (r : V → W) (l : Lit V) : Lit W :=
  match l with
  | pos p => pos (r p)
  | neg n => neg (r n)

def CNF.rename (formula : CNF V) (r : V → W) : CNF W :=
  formula.map fun c => c.map (Lit.rename r)

theorem evalRename (f : V → W) (formula : CNF V) (a : W → Bool) :
    (formula.rename f).eval a = formula.eval (a ∘ f) := by
  simp only [CNF.eval, CNF.rename, List.all_map]
  apply congrArg
  funext x
  unfold Lit.rename Clause.eval Lit.eval
  simp only [Function.comp_apply, List.any_map]
  apply congrArg
  funext y
  cases y
  all_goals rfl

theorem sizeRename (f : V -> W) (formula : CNF V) :
  (formula.rename f).size = formula.size := by
    simp[CNF.size, CNF.rename]

theorem evalAppend (f1 f2 : CNF V) (a : V → Bool) :
    (f1 ++ f2).eval a = (f1.eval a && f2.eval a) := by
  simp only [CNF.eval, List.all_append]

-- def Lit.opt_eval (tau : X → Bool) : Lit (X ⊕ Y) → Option Bool :=
--   fun v => match v with
--   | pos p => p.getLeft?.map tau
--   | neg n => n.getLeft?.map (fun x => !(tau x))

def Encodes (phi : CNF (X ⊕ Y)) (f : (X → Bool) → Prop) : Prop :=
  forall tau : X → Bool, f tau ↔ exists sigma, phi.eval (Sum.elim tau sigma)

-- todo use this lemma to make proofs cleaner
-- renaming main vars encodes a new f, that maps vars through r
theorem encodesRename (Hencodes: Encodes phi f) :
  Encodes (phi.rename (Sum.map r id)) (fun tau' => f (tau'∘r)) := by
  unfold Encodes at *
  intros tau
  simp [Hencodes (tau∘r), evalRename, Sum.elim_comp_map]

structure Encoding (f : (X → Bool) → Prop) where
  Aux : Type
  [auxFintype : Fintype Aux]
  formula : CNF (X ⊕ Aux)
  encodes : Encodes formula f

def Encoding.congruent {f f' : (X → Bool) → Prop} (Hf: ∀t, f t ↔ f' t) (E: Encoding f) : Encoding f' :=
  letI := E.auxFintype
  ⟨E.Aux,
   E.formula,
   by intro tau; rw[← Hf]; apply E.encodes⟩


def Encoding.auxiliaries (enc : Encoding f) : Nat :=
  letI := enc.auxFintype
  Fintype.card (enc.Aux)

def AMO n (assignment : Fin n → Bool) : Prop :=
  ∀ i j, i ≠ j → ¬(assignment i)∨¬(assignment j)

-- Unit is to pass z
def AMO' n (assignment : Fin n⊕Unit → Bool) : Prop :=
  AMO n (assignment ∘ inl) ∧
  (∀ i : Fin n, ¬ (assignment ∘ inl) i ∨ (assignment ∘ inr) ())

def AtMost2 n (assignment : Fin n → Bool) : Prop :=
  ∀ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k → ¬(assignment i)∨¬(assignment j)∨¬(assignment k)

-- if tau has AMO, then image touched by true variable is AMO too (for col and row in Chen's encoding)
theorem AMO_image (f : Fin n -> Fin m) {tau : Fin n -> Bool} (h : AMO n tau) :
  AMO m (fun j => decide (∃ i, tau i = true ∧ f i = j)) := by -- decide transforms proposition into boolean
  unfold AMO at *
  intros i j Hij
  by_contra Hcontra
  push Not at Hcontra
  simp only [decide_eq_true_eq] at Hcontra
  rcases Hcontra with ⟨⟨i1, ⟨ht1, hf1⟩⟩, ⟨i2, ⟨ht2, hf2⟩⟩⟩
  grind

-- given f, given h (mapping variables to auxiliaries implied by them), a downward closed g (e.g. AMO call on columns and rows). and phi an encoding of g
-- and given: forall assignment tau, f(tau) ↔ g(h(x, s.t. tau x = true))
-- then: f is encoded by: {forall x, forall v ∈ h(x), {¬x, v} and phi(v) (renamed appropriately)}

-- it first looks annoying that h provides a list and g needs to split it in two (e.g. col and row). but in practice the type of the list will be of type X⊕Y, so its simple to split them

--todo rename. thats not recursive, simply a step in recursion
def recursiveEncoding (phi : CNF (V ⊕ Y)) (h : Fin n -> List V) : CNF (Fin n⊕(V⊕Y)) :=
(List.finRange n).flatMap (fun x =>
  (h x).map (fun v => [Lit.neg (inl x), Lit.pos ((inr∘inl) v)]))
  ++ phi.rename (Sum.elim (inr∘inl) (inr∘inr))

-- we need 2 lemmas about recursive encoding

-- 1. if sigma satisfies recEnc with tau => tau i → ∀v ∈ h i, sigma v (sigma is indeed implied by tau, through h)
theorem RE_sound (phi : CNF (V ⊕ Y)) (h : Fin n -> List V)
  (Hσ : (recursiveEncoding phi h).eval (Sum.elim τ σ)) :
    ∀i, τ i → (∀v ∈ h i, σ (inl v)) := by
    intros i Hi v Hv
    simp[recursiveEncoding, CNF.eval] at Hσ
    have ⟨Hsigma1, Hsigma2⟩ := Hσ
    specialize Hsigma1 i v Hv
    simp[Clause.eval, Lit.eval, Hi] at Hsigma1
    exact Hsigma1

-- 2. completeness of the recursive step:
-- if `Img` is exactly the image of the true variables of `tau` under `h`, and `g` holds on it,
-- then there is an auxiliary assignment `sigma` whose `V`-part is exactly `Img`
-- (`sigma ∘ inl = Img`) and which satisfies the recursive encoding together with `tau`.

theorem RE_complete (phi : CNF (V ⊕ Y)) (h : Fin n -> List V) (g : (V -> Bool) -> Prop)
    (Hphi : Encodes phi g) (tau : Fin n -> Bool) (Img : V -> Bool)
    (Himg : ∀ x, Img x = true ↔ ∃ i, tau i = true ∧ x ∈ h i)
    (Hg : g Img) :
    ∃ σ : V ⊕ Y → Bool, (σ ∘ inl) = Img ∧
      (recursiveEncoding phi h).eval (Sum.elim tau σ) := by
  -- recursiveEncoding: full enc
  -- auxiliarie are V and Y.
  -- sigma we search is over both auxiliaries.
  -- Img describes the V part. Hphi gives sigma for right part (Aux for recursive part)
  unfold Encodes at Hphi
  specialize Hphi Img
  have ⟨sigmar, Hsigmar⟩ := (Hphi.mp Hg)
  refine ⟨Sum.elim Img sigmar, ?_⟩
  simp
  simp[recursiveEncoding, evalAppend, evalRename]
  constructor
  · simp[CNF.eval, Clause.eval, Lit.eval]
    grind
  · apply Hsigmar


theorem recursiveEncodingSize (phi : CNF (V ⊕ Y)) (h : Fin n -> List V) : (recursiveEncoding phi h).size = ((List.finRange n).map (fun x => (h x).length)).sum + phi.size := by simp[recursiveEncoding, CNF.size, CNF.rename]



def DownwardClosed (g: (V -> Bool) -> Prop) : Prop := ∀S S': V -> Bool, g S ∧ (∀x, S' x = true → S x = true) → g S'

-- why is this helpful? it generalizes the recursive step for chen, bipartite, clique, multipartite and others

-- Gmeaning is the most important part. I still didnt quite fully get what it meant
theorem projectionLemma [DecidableEq V] (f : (Fin n -> Bool) -> Prop) (h : Fin n -> List (V)) (g : (V -> Bool) -> Prop) (phi : CNF (V ⊕ Y))
  (Hdc : DownwardClosed g)
  (Hphi : Encodes phi g)
  (Gmeaning : ∀ tau Img, (∀ x, Img x = true ↔ ∃ i, tau i = true ∧ x ∈ h i) → (f tau ↔ g Img)) : Encodes (recursiveEncoding phi h) f := by
  intros tau
  constructor
  · intros Htau
    sorry
  · intros Hsigma
    have ⟨sigma, Hsigma'⟩ := Hsigma
    specialize Gmeaning tau (sigma ∘ inl)
    sorry
    -- skip now



-- i think we might need


  -- follows from 2 lemmas about recursiveEncoding


--why is this true?

-- => : determine v : (basically  h(tau=true)).
-- split cases on recursiveEncoding:
-- 1. List.finRange... : maps vars to auxiliaries. it  has  to match v we  defined at start
-- 2. phi.rename... : basically Hphi, renamed

-- <= : we know g over aux, and link between aux and vars.
-- we can rebuild the meaning of vars from this. (e.g. AMO col ∧ AMO row => amo x by injectivity)
-- but g is generalized. I guess we use Gdownwardclosed here, but Im not sure how.

-- not quite. we connect simply phi to g, then we need to connect g to f using Gmeaning and Gdc. how?
-- we need f tau. we get this from g (h(tau x=true)). maybe this is hard. but we can take a larger set, using Gdc!
-- since we have phi, it will determine what is true in g -> probably larger than what we need above. ---missing step here.
