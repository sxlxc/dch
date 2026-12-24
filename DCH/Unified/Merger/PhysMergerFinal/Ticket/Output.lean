module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Peripheral
public import DCH.Unified.Merger.PhysMergerFinal.Refinement.Decoded
public import DCH.Unified.Merger.PhysMergerFinal.CrossingWire.Geometry
import Mathlib.Tactic

/-! Event output specified up to the search parameters. The search chains and windows are supplied by the publication stage. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open DCH.Unified.JoinDelete
open Fusion
open Reverse (Entry Sheet Links Fits EventAt)
open Launch (oldInner edited family)
open CertRefine.Seed (Contains)
open GuardWindowBridge Schedule DisjointCoreBack
open FingerTree24Mut (Step)
open Contact (firstNode lastNode far separator divider)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory}
  {w : Work root I J K G u b flip p xs h f src out} {τ : Params}
  {x : Data} {sd : Bool} {base g g' : Heap} {east : Bool} {s t v : State}
  {es ys : List Entry} {en : Entry} {events old news : List Event} {item : Event}
  {q : Exact.Query} {j : BandJob} {z : BoundRec}
  {bands : List (SiteBand (oldInner w τ) (edited w τ) (family w τ))}
  {e : EventAt w τ}

open Reverse (Entry Sheet Links Fits)
open Refinement (rack)

variable {S T : Finset Point} {H : Finset Shortcut}

/-- Only equality endpoints of reverse pieces generate events. A
cut at an old site boundary does not generate an event. The boolean selects
the edited lane for the left bridge contact. This is the left endpoint of
a reverse piece, where the edited lane is about to move below the other. -/
def endAt (east : Bool) : ReverseEnd S T H → List (Bool × EdgeEquality S T H)
  | .equality e => [(east,e)]
  | .cut _ => []

def ends : SiteBand S T H → List (Bool × EdgeEquality S T H)
  | .ordinary _ => []
  | .reversed l r => endAt false r ++ endAt true l

def fields (east : Bool) (q : Exact.Query) (i : ℕ) (next : Word) : TieBookWrapper.Row :=
  let a := Word.ptr (firstNode east q).node
  let b := Word.ptr (lastNode east q).node
  ![a,b,.ptr i,next,.nil,.nil,.nil,.nil,a,b]

def edges (east : Bool) (q : Exact.Query) : CrossingWire.Edges := ⟨q.a,q.b,q.c,q.d,east⟩

/-- The search parameters other than the separator are ghost data. -/
def Stamped (w : Work root I J K G u b flip p xs h f src out) (τ : Params) (div : Heap)
    (pt : Bool × EventAt w τ) (item : Event) :=
  ∃ q, Found w τ pt.1 pt.2 q ∧ item.row = fields pt.1 q item.query.sep (item.row 3) ∧
    item.query.z = separator q ∧ div.lookup item.query.sep = some (divider q)

structure Output (w : Work root I J K G u b flip p xs h f src out) (τ : Params)
    (s v : State) (es : List Entry)
    (bands : List (SiteBand (oldInner w τ) (edited w τ) (family w τ)))
    (raw : List Event) (div : Heap) : Prop where
  bank : ∀ i, i ≠ Emit.source 3 → saved v i = saved s i
  log : Contact.Log v.heap raw
  head : saved v (Emit.source 3) = headE raw
  split : Split (div ∪ (w.ext ∪ f)) div (w.ext ∪ f)
  keys : div.keys = (dividers raw).toFinset
  separate : (dividers raw).Nodup
  storage : Split (rack w raw div) (Emit.eventHeap raw) (div ∪ (w.ext ∪ f))
  sheet : Sheet w.data (!b) (rack w raw div) v.heap es
  ordered : ∃ high low : List (Mark w τ), Fringe w τ true high ∧ Fringe w τ false low ∧
    (high ++ bands.reverse.flatMap ends ++ low).Forall₂ (Stamped w τ div) raw


end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
