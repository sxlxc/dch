module

public import DCH.Merger.Static
import Mathlib.Tactic

/-! # Public merger interface (§3.1)

Each side is a chain. The chains may share any number of coordinates.
One union locator is published per visible coordinate, and the operation
selects the side on which an occurrence is replaced.
-/

@[expose] public section

namespace DCH.Merger

structure Inputs where
  left : List Point
  right : List Point

def Inputs.side (I : Inputs) (right : Bool) := if right then I.right else I.left

def Inputs.write (I : Inputs) (right : Bool) (L : List Point) : Inputs :=
  if right then {I with right := L} else {I with left := L}

noncomputable def Inputs.points (I : Inputs) : Finset Point := I.left.toFinset ∪ I.right.toFinset

noncomputable def Inputs.visible (I : Inputs) : List Point := UpperChain I.points

/-- Both lists consist exactly of their own strict upper vertices in order. -/
def Inputs.Legal (I : Inputs) : Prop :=
  I.left = UpperChain I.left.toFinset ∧ I.right = UpperChain I.right.toFinset

/-- Replace precisely the occurrence supplied by its locator. The public
legality premises ensure there is exactly one such occurrence. -/
noncomputable def splice (p : Point) (fresh : List Point) : List Point → List Point
  | [] => []
  | x :: xs => if x = p then fresh ++ xs else x :: splice p fresh xs

noncomputable def Inputs.replace (I : Inputs) (right : Bool) (p : Point) (fresh : List Point) :
    Inputs := I.write right (splice p fresh (I.side right))

structure LegalReplace (I : Inputs) (right : Bool) (p : Point) (fresh : List Point) : Prop where
  present : p ∈ I.side right
  exposed : p ∈ I.visible
  result : (I.replace right p fresh).Legal
  shrinking : upperClosure ((I.replace right p fresh).side right).toFinset ⊆
    upperClosure (I.side right).toFinset

noncomputable def Inputs.report (before after : Inputs) : List Point :=
  after.visible.filter fun x => decide (x ∉ before.visible)

structure LocatorTable where
  locate : Point → ℕ
  deref : ℕ → Option Point

def LocatorTable.Valid (loc : LocatorTable) (I : Inputs) : Prop :=
  ∀ p ∈ I.visible, loc.deref (loc.locate p) = some p

theorem LocatorTable.injOn {loc : LocatorTable} {I : Inputs} (h : loc.Valid I) :
    Set.InjOn loc.locate {p | p ∈ I.visible} := by
  intro p hp q hq he
  exact Option.some.inj ((h p hp).symm.trans ((congrArg loc.deref he).trans (h q hq)))

structure CallResult (σ : Type) where
  state : σ
  output : List ℕ
  time : ℕ
  peak : ℕ

/-- The calls are represented as evaluation relations to permit fresh choices
of addresses. A concrete realization supplies actual steps and peak space. -/
structure Operations (σ : Type) where
  create : List Point → List Point → CallResult σ → Prop
  replace : σ → Bool → ℕ → List Point → CallResult σ → Prop
  space : σ → ℕ
  read : σ → ℕ → Option Point

/-- Paper Theorem 4's interface with an amortized potential. The representation is
stateless in the caller: a successful call publishes all newly visible locators
and preserves every surviving visible address for the next call. -/
structure Spec {σ : Type} (ops : Operations σ) (rep : σ → Inputs → LocatorTable → Prop)
    (potential : σ → ℕ) (C : ℕ) : Prop where
  locators : ∀ s I loc, rep s I loc → loc.Valid I ∧
    (∀ p ∈ I.visible, ops.read s (loc.locate p) = some p)
  live : ∀ s I loc, rep s I loc → ops.space s ≤ C*(1+I.left.length+I.right.length)
  create_total : ∀ I : Inputs, I.Legal → ∃ r, ops.create I.left I.right r
  create_correct : ∀ I : Inputs, I.Legal → ∀ r, ops.create I.left I.right r →
    ∃ loc, rep r.state I loc ∧ r.output = I.visible.map loc.locate ∧
      r.time + potential r.state ≤ C*(1+I.left.length+I.right.length) ∧
      r.peak ≤ C*(1+I.left.length+I.right.length)
  replace_total : ∀ s I loc, rep s I loc → ∀ d p L, LegalReplace I d p L →
    ∃ r, ops.replace s d (loc.locate p) L r
  replace_correct : ∀ s I loc, rep s I loc → ∀ d p L, LegalReplace I d p L →
    ∀ r, ops.replace s d (loc.locate p) L r →
      let I' := I.replace d p L
      ∃ loc', rep r.state I' loc' ∧ r.output = (I.report I').map loc'.locate ∧
        (∀ q ∈ I.visible, q ∈ I'.visible → loc'.locate q = loc.locate q) ∧
        r.time + potential r.state ≤ potential s + C*(1+L.length+r.output.length) ∧
        r.peak ≤ C*(1+I.left.length+I.right.length+L.length)

end DCH.Merger
