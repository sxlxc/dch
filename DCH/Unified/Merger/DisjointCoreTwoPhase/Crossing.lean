module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.WalkSite
public import DCH.Unified.Merger.DisjointCoreTwoPhase.EventPorts
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open FingerTree24Mut (Step)
open GuardWindowBridge Schedule DisjointCoreBack.LocalSearch
open PerturbCmp
namespace Crossing

structure Contact where
  query : MergerBands.Update.Query
  source : Loc
  a : Loc
  b : Loc
  old : Line

def Contact.line (c : Contact) : Line := ⟨c.old.addr,c.a,c.b,none,none,none⟩
def Contact.bound (c : Contact) (d : BoundRec) : BoundRec :=
  ⟨d.addr,.equality,c.source,some c.line⟩
def Contact.finish (c : Contact) (z : SiteData) (back : Bool) :=
  if back then {z with hi := c.bound z.hi} else {z with lo := c.bound z.lo}

structure Geometry (c : Contact) (back : Bool) (τ : Params)
    {S T : Finset Point} {G : Finset Shortcut} (e : EdgeEquality S T G) : Prop where
  vertex : c.source.eval τ = if back then e.l else e.r
  edge : Adjacent (upperVertices T) (c.a.eval τ) (c.b.eval τ)
  meet : e.point ∈ segment ℝ (c.a.eval τ) (c.b.eval τ)
  column : e.point.1 = c.query.z.evalX τ

variable {c : Contact} {back : Bool} {z : SiteData} {s : State} {f : Heap}

theorem Geometry.matches {τ : Params} {S T : Finset Point} {G : Finset Shortcut}
    {e : EdgeEquality S T G} (a : Geometry c back τ e) :
    (boundary (c.finish z back) back).matches τ back (.equality e) := by
  rw [show boundary (c.finish z back) back = c.bound (boundary z back) by cases back <;> rfl]
  exact ⟨rfl,a.vertex,c.line,rfl,a.edge,a.meet⟩

structure RowsAt (f : Heap) (d : BoundRec) (c : Contact) (back : Bool) : Prop where
  inv : d.kind = .inverted
  line : d.line = some c.old
  bound : ∃ stop, f.lookup d.addr = some (boundRow d stop)
  edge : f.lookup c.old.addr = some (lineRow c.old)
  sep : ∃ r, f.lookup c.query.sep = some r ∧
    r (if back then 1 else 2) = .ptr c.source.cache ∧
    r 3 = .ptr c.a.cache ∧ r 4 = .ptr c.b.cache
  cache : f.lookup c.source.cache = some (cached c.source)
  diff : d.addr ≠ c.old.addr

theorem RowsAt.mono {d : BoundRec} {h : Heap}
    (a : RowsAt f d c back) (inc : Seed.Contains f h) : RowsAt h d c back := by
  obtain ⟨k,l,⟨stop,b⟩,e,⟨r,lk,x⟩,cache,ne⟩ := a
  exact ⟨k,l,⟨stop,inc _ _ b⟩,inc _ _ e,⟨r,inc _ _ lk,x⟩,inc _ _ cache,ne⟩

/-- Read the two facing caches and the surviving endpoint from the
intersection divider. Both the line and the boundary are reused in place. -/
def patch (back : Bool) : Step R_tp 10 := .seqList [
  .read (port 0) (if back then 3 else 2) (port 1),.read (port 1) 2 (port 2),
  .read (slot (Emit.source 2)) (if back then 1 else 2) (port 3),
  .read (port 3) 6 (port 4),.read (slot (Emit.source 2)) 3 (port 5),
  .read (slot (Emit.source 2)) 4 (port 6),.clear (port 7),.const 0 (port 8),
  .write (port 2) 0 (port 5),.write (port 2) 1 (port 6),
  .write (port 2) 2 (port 7),.write (port 2) 3 (port 7),.write (port 2) 4 (port 7),
  .write (port 1) 0 (port 8),.write (port 1) 1 (port 3),
  .write (port 1) 3 (port 7),.write (port 1) 4 (port 4)]

def replace (h : Heap) (d : BoundRec) (c : Contact) :=
  (h.insert c.old.addr (lineRow c.line)).insert d.addr (boundRow (c.bound d))

end Crossing

end DCH.Unified.Merger.DisjointCoreTwoPhase
