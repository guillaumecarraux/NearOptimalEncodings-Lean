import Main.Main
import Main.ChenEncoding
import Main.Lemma1
import Main.Combinators

-- G is THE complete p-partite graph (p ≈ sixth root of n), each part containing q (cube root of n)
-- this means vertices from each part are only connected to all vertices from other parts

-- key insight: at most one edge is selected ↔ (a) AMO vertex from each part is selected and (b) AtMost2 parts contain a selected vertex

-- we can define our encoding using the projection lemma:

-- ME (Multipart Enc.) is not recursive! but uses generalized product encoding  (section 4)



-- we need a h, g,
-- def chenH (hpq : n <= q*p) (hq : 0 < q) : Fin n -> List (Fin p⊕Fin q) := fun x => [inl (chenRow hpq x), inr (chenCol hq x)]
-- h: what helpers are implied by x (=> 2 vertices touching an edge)


-- def chenG p q  : ((Fin p ⊕ Fin q) -> Bool) -> Prop := fun v => AMO p (v ∘ inl) ∧ AMO q (v ∘ inr)
-- g: define a condition on helpers (=> for all parts, AMO'(elements of parts, z_k), and AtMost2 of all z)
-- -> z_k are switches for parts. z is on if an element in the part is true

-- z_k can be anything, but the AM2 forces the smallest amount of z that work (only 1 when parts contain a true)

-- encoding for parts: needs to retrieve elements from a part easily. a function ? Fin p -> Fin q (first select part, then select element). seems good.

-- lets not define encoding directly, rather prove it exists and use some E as parameter

variable {p q : Nat}
local notation "Vertex" => Fin p × Fin q

local notation "Edge" => Vertex × Vertex

open Sum (inr inl)

def indexEdges (e : Fin n -> Edge) : Prop := Function.Injective e ∧ (∀ i, (e i).1.1 < (e i).2.1)

-- need to show that this is enough to create an injective map
theorem existsEdges (Hn : n ≤ p.choose 2 * q * q) : ∃ e : Fin n -> Edge, indexEdges e := sorry

def ME_H (e : Fin n -> Edge) : Fin n -> List Vertex := fun i => [(e i).1, (e i).2]

-- forall parts (indexed by k), check AMO with the following assignment. when asking for a vertex, assignment (part k, vertex v). when asking for z, return assignment of z_k. This is all very confusing, recall that its all functions.

-- determine which part were touched
def touched (α  : Vertex → Bool) : Fin p → Bool :=
  fun k => (∃j, α (k,j) = true)

-- map (index in part + current z) into (vertex + z)
def partMap (k : Fin p) : Fin q ⊕ Unit → Vertex ⊕ Fin p :=
  Sum.elim (fun j => inl (k,j)) (fun _ => inr k)

-- give G1 for a given part.
-- a tricky part is to convert from 'current k', marked as Unit, to real index (Fin p). partMap helps doing this
def ME_Gk (k: Fin p) (α : Vertex ⊕ Fin p → Bool) : Prop :=
  AMO' q (α ∘ partMap k)

-- first part of g: all parts have AMO, and z_k flags it
def ME_G1 (α : (Vertex⊕Fin p) -> Bool) : Prop :=
  ∀ k, ME_Gk k α

/-when passing i to assignment∘inr, we pass (inr i) to assignment, which will compute what we want: the assignment for z-/
def ME_G2 (α : (Vertex⊕Fin p) -> Bool) : Prop :=
  AtMost2 p (α ∘ inr)

-- conjunct of G1 and G2
def ME_Gz (α : (Vertex⊕Fin p) -> Bool) : Prop := (fConj ME_G1 ME_G2) α

-- real g we want, without g. it doesnt need AMO', but is equivalent to ME_gz
def ME_G (α : Vertex -> Bool) : Prop :=
  (∀k, AMO q fun j => α (k,j)) ∧ AtMost2 p (touched α)

--to match ME_Gz into ME_G, we need to move the z from the main variables to being aux variables:
def ShiftMainAux [Fintype Z] (E : Encoding (X := (V⊕Z)) f) :
  Encoding (X:=V) (fun tau => ∃ z, f (Sum.elim tau z)) :=
  letI := E.auxFintype
  ⟨Z⊕E.Aux,
  E.formula.rename (Sum.elim (Sum.elim inl (inr∘inl)) (inr∘inr)),
  by
    intros tau
    have HE := E.encodes
    simp[Encodes, evalRename] at *
    constructor
    · intros Hz
      have ⟨z, Hz⟩ := Hz
      specialize HE (Sum.elim tau z)
      have ⟨sigma, HE⟩  := HE.mp Hz
      refine ⟨Sum.elim z sigma, ?_⟩
      have key : Sum.elim tau (Sum.elim z sigma) ∘ Sum.elim (Sum.elim inl (inr ∘ inl)) (inr ∘ inr)
        = Sum.elim (Sum.elim tau z) sigma := by
        funext x
        rcases x with (a | a) | a <;> rfl
      rw [key]
      apply HE
    · rintro ⟨sigma,Hsigma⟩
      refine ⟨sigma∘inl, ?_⟩
      apply (HE _).mpr
      refine ⟨sigma∘inr, ?_⟩
      have key : Sum.elim (Sum.elim tau (sigma ∘ inl)) (sigma ∘ inr) =
        (Sum.elim tau sigma ∘ Sum.elim (Sum.elim inl (inr ∘ inl)) (inr ∘ inr)) := by
          funext x
          rcases x with (a | a) | a <;> rfl
      rw[key]
      apply Hsigma
  ⟩

-- is this trivial by setting z = touched k?
theorem ME_G_Equivalence (α: Vertex → Bool) :  ME_G α ↔ ∃z, ME_Gz (Sum.elim α z) := by
  unfold ME_G ME_Gz
  constructor
  · rintro ⟨H1, H2⟩
    refine ⟨touched α, ?_⟩
    simp only[fConj, ME_G1, ME_G2, ME_Gk]
    constructor
    · intros k
      simp[AMO', partMap, touched]
      constructor
      · simp [Function.comp_def, Sum.elim_inl]
        apply H1
      · grind[touched, AtMost2]
    · simp only[Sum.elim_comp_inr]
      exact H2
  · rintro ⟨z, ⟨H1, H2⟩⟩
    simp only[partMap, ME_G1, ME_G2, ME_Gk] at *
    constructor
    unfold AMO' at H1
    simp [Function.comp_def, Sum.elim_inl] at H1
    · intros k
      specialize H1 k
      grind
    · simp only [Sum.elim_comp_inr] at H2
      simp[AMO', Function.comp_def, Sum.elim_inl] at H1
      simp [AtMost2, touched, AMO] at *
      grind

--> AM2 will not be done. We assume its existence (and bound)

-- we need q > 4 to have chenEncoding' to be valid

-- I want a formula that combines p different AMO, with different Aux variables. this is actually tricky, because i cannot really write its type. so i really need some combinator: comb (prev: CNF (Fin q⊕Aux)). main vars from
-- actually this should maybe be an encoding? yes an encoding of ME_G, with increasing p!

-- lets split encoding of each part:
def encG1 (E : Encoding (AMO' q)) : Encoding (X:=(Vertex⊕Fin p)) ME_G1 :=
  letI := E.auxFintype
  ⟨Fin p × E.Aux,
   (List.finRange p).flatMap (fun k => E.formula.rename (Sum.elim (inl∘partMap k) (fun j => inr (k, j)))),
   by
    have Hencodes := E.encodes
    unfold ME_G1
    simp[partMap, ME_Gk]
    -- have H' := encodesRename (r := fun j => (,j)) Hencodes

    -- grind[encodesRename]

    -- not a very important thm
    sorry
   ⟩

def encG2 (E : Encoding (AtMost2 p)) : Encoding (X:=(Vertex⊕Fin p)) ME_G2 :=
  letI := E.auxFintype
  ⟨E.Aux,
  E.formula.rename (Sum.map inr id),
  by
    have Hencode := E.encodes
    unfold ME_G2
    grind[encodesRename]
  ⟩

def encGz (E': Encoding (AMO' q)) (E2 : Encoding (AtMost2 p)) : Encoding (X:=(Vertex⊕Fin p)) ME_Gz :=
  ConjunctionCombinator (encG1 E') (encG2 E2)

def encG (Ez : Encoding (X:=(Vertex⊕Fin p)) ME_Gz) : Encoding (X:=Vertex) ME_G :=
  Encoding.congruent (fun tau => (ME_G_Equivalence tau).symm) (ShiftMainAux Ez)



-- what we want iencoding p times the same thing, each time with different Aux. so we need to put Aux somehow together
-- the only way I see is recursive ⊕.

-- theorem combineFormulasEncodesME_G (AM2Encoding : Encoding (AtMost2 n)): combineFormulas (...) AM2Encoding.formula

-- this is mostly intuitive: if I have AMO and AM2 in set S, then it also works for a subset of S'.
-- proof simply breaks it into cases
theorem ME_G_DownwardClosed : DownwardClosed (V := Vertex) ME_G := by
  unfold DownwardClosed ME_G
  intros S S' Hg
  have ⟨⟨Hamo1, Hamo2⟩, Hsubs⟩ := Hg
  clear Hg
  constructor
  · intros k i j Hij
    rcases Hamo1 k i j Hij with h | h <;> grind
  · intros i j k Hijk
    rcases Hamo2 i j k Hijk with h | h | h <;> grind[touched]

-- (Himage : ∀ tau Img, (∀ x, Img x = true ↔ ∃ i, tau i = true ∧ x ∈ h i) → (f tau ↔ g Img))
-- theorem ChenHimage : ∀ (tau : Fin n → Bool) (Img : Fin p ⊕ Fin q → Bool), (∀ x, Img x = true ↔ ∃ i, tau i = true ∧ x ∈ chenH hpq hq i) → (AMO n tau ↔ chenG p q Img) := sorry -- todo
theorem ME_G_Himage (e : Fin n -> Edge) (He : indexEdges e) : ∀ (tau : Fin n -> Bool) (Img : Vertex -> Bool), (∀ x, Img x = true ↔ ∃ i, tau i = true ∧ x ∈ (ME_H e) i) → (AMO n tau ↔ ME_G Img) := by
  intros tau img Himg
  constructor
  · grind[AMO, ME_G ,touched, indexEdges, AtMost2, ME_H]
  ·
    simp[ME_G, ME_H] at *
    intros H1 H2 i j Hij
    by_contra! Hcontra
    -- here comes the important part
    -- I need to use injectivity of e
    -- get 2 edges e1 and e2 from (e i) and (e j)
    -- get Himg for all 4 vertices
    -- it can break in many ways : either 2 are in one part, or more than 2 parts are touched.

    -- I want to skip this








def multipartiteEncoding (E': Encoding (AMO' q)) (E2 : Encoding (AtMost2 p)) (e : Fin n -> Edge) (He : indexEdges e) : Encoding (AMO n) :=
  let phiEnc := (encG (encGz E' E2))
  letI := phiEnc.auxFintype
  ⟨Vertex ⊕ phiEnc.Aux,
  linkAuxiliaries phiEnc.formula (ME_H e),
  projectionLemma (AMO n) (ME_H e) ME_G phiEnc.formula ME_G_DownwardClosed phiEnc.encodes (ME_G_Himage e He)⟩

-- open Classical in


-- we have s =: √(2n) vertices in the graph. split in: p parts of q elements
-- q := ³√n
-- p := s/q +2

-- if we can prove there exists a cube larger than l, then Nat.find can provide the smallest one
theorem exists_cube (n : Nat) : ∃ l, n ≤ l*l*l := ⟨n, by induction n <;> nlinarith⟩

noncomputable def cbrt (n : Nat) : Nat := Nat.find (exists_cube n)


-- we dont choose p, q here. this will be too annoying, we simply pick 2 valid p and q

theorem Theorem1 :
  ∃ (c: Nat), ∀n (Hpq : n ≤ (p.choose 2) * q*q) (E2 : Encoding (AtMost2 p)) (HAM2 : ∃ d, E2.formula.size ≤ d*p*p), ∃ (e : Fin n -> Edge) (enc: Encoding (AMO n)), -- do i need indexEdges in conclusion ? I think not, i can take any e, and I will take one which allows the right encoding
  enc.formula.size ≤ 2*n + p*(2*q + c*Nat.sqrt q) + E2.formula.size := sorry
