module

public import DCH.JoinDelete.ExtractorRouteLinks
import Mathlib.Tactic

/-! Recover both newly allocated levels from the two creation traces. Each actual output shell is separate from the old client rows and both caches. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open SharedHandle.Alignment (Item locate addresses)
open ExtractorMove (Mem)
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}

namespace Routed
open ForkPath.Borrowed.Compact
open Merger.Physical.PaperReplace.Direct.Junction.Gaps
open Books (ResidentState)
open History
open Zig

local notation "cap_" => bound Books.rate
variable {s : Cache} {g : Point → ℕ} {π : Equiv.Perm ℕ}
  {a : CallResult ResidentState}

open ExtractorMove (Local)
variable {D : Physical.Directory} {h : Storage} {dir l r i : ℕ}
  {u t : Local} {w z : History.State} {b : Port.Store}
  {book : LocatorTable} {e : Request} {fields : Port.Table a.state}

variable {k : Storage} {x : Cell} {xs A B : List Cell} {es : List Item}
open ExtractorInstall (cacheRows ready_copy)
open ForkPath.Borrowed

namespace Site
variable {x y : Site}

open LocatorStack (Stack BatchFrame After region)
open ExtractorInstall (PointsAt)
variable {slots : Point → List ℕ} {S : Finset Point} {node : ℕ} {c : Cell}

variable {m n n' : Mem} {R U : Finset Point} {N V thirdRoot : ℕ}
  {ans out : CallResult Cache} {cells : List Cell}

theorem Born.each (born : Born D m n node l r S R N cells x ans) (hc : c∈cells) :
    x.Slot c.point c.addr ∧ c.addr∉m.heap.keys := by
  obtain ⟨dir,start,a,fields,run,rfl⟩ := born.actual
  have free := start.output c.addr (List.mem_map_of_mem hc)
  refine ⟨⟨external_of_transfer start.stored free,start.locators c hc⟩,?_⟩
  intro mem
  obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp mem))
  exact free (Finmap.mem_of_lookup_eq_some (start.before _ _ lk))

def PublishedAt (h : Storage) (x y : Site) (xs : List Cell) :=
  ∀c∈xs,x.Slot c.point c.addr ∧ y.free c.addr ∧ c.addr∉h.keys

structure Levels (D : Physical.Directory) (h : Storage) (x y : Site)
    (n : Mem) (l r : ℕ) (S U : Finset Point) (A B : List Cell) : Prop where
  old : Extends h n.heap
  opened : OpenPair D h x y
  heap : x.heap=n.heap
  first : Thread n.heap l A
  second : Thread n.heap r B
  left : JoinVisibility.HullList D n.heap S A
  right : JoinVisibility.HullList D n.heap (S∪U) B
  newA : PublishedAt h x y A
  newB : PublishedAt h y x B
  separate : (A.map Cell.addr).Disjoint (B.map Cell.addr)
  root : n.reg 13=.ptr r
  child : FingerTree.Code.read n.heap r 3=some (.ptr l)

theorem Initialized.levels (init : Initialized D m l r thirdRoot S R U N V n n' x y ans out) :
    ∃l' r' A B,Levels D m.heap (x.movedTo n'.heap) y n' l' r' (S∪R) U A B ∧
      A.length≤N ∧ B.length≤A.length+V := by
  obtain ⟨l',r',A,B,a,_,b⟩ := init.run
  have ext : Extends n.heap n'.heap := b.before
  have more : Extends x.heap n'.heap := by rw [a.heap];exact ext
  have old (j) (mem : j∈m.heap.keys) : j∈n.heap.keys := by
    obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp mem))
    exact Finmap.mem_of_lookup_eq_some (a.before _ _ lk)
  refine ⟨l',r',A,B,⟨a.before.trans ext,init.open_pair,rfl,a.root.level.extend ext,b.root.level,
    JoinFork.hull_extend a.hull ext,b.hull,?_,?_,?_,b.top,?_⟩,a.count,b.count⟩
  · intro q hq
    obtain ⟨slot,off⟩ := a.each hq
    have mem : q.addr∈n.heap.keys := a.hull.chain.live _ (List.mem_map_of_mem hq)
    exact ⟨Slot.extend (x:=x) slot more,b.shared.physical.private_ _ mem,off⟩
  · intro q hq
    obtain ⟨slot,off⟩ := b.each hq
    refine ⟨slot,a.shared.outside_free ?_,fun hit => off (old _ hit)⟩
    change q.addr∉x.heap.keys
    rw [a.heap];exact off
  · intro j ha hb
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
    exact (b.each hq).2 (a.hull.chain.live _ ha)
  · simp [FingerTree.Code.read,b.root.data,JoinLevel.header]

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
