module

public import DCH.JoinDelete.ExtractorRouteStack
public import DCH.JoinDelete.ForkVertical
import Mathlib.Tactic

/-! Attaching the occurrence links preserves both caches and the saved-slot invariant. Only stacks outside the two private regions are modified. -/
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

def Loose (x : Site) (slots : Point → List ℕ) (xs : List Cell) :=
  ∀c∈xs,∀j∈region slots c,x.free j

theorem attach_one (fr : BatchFrame x.heap k slots xs) (old : Valid D x)
    (off : Spared h x y) (safe : Loose x slots xs) :
    Valid D (x.movedTo k) ∧ Spared h (x.movedTo k) (y.movedTo k) := by
  have open_ : Spared h (x.movedTo k) (y.movedTo k) := by
    refine ⟨off.1,?_⟩
    intro q hit
    obtain ⟨j,pub,free,miss⟩ := off.2 q hit
    exact ⟨j,⟨pub.external,(fr.fields j 3 (by decide) (by decide) (by decide)).trans pub.field⟩,free,miss⟩
  refine ⟨moved old k ?_ ?_ ?_,open_⟩
  · intro i used
    exact Paper.Refresh.lookup_congr (fr.outside i (fun c hc mem => used (safe c hc i mem)))
  · obtain ⟨reg,es,pre,_⟩ := old.physical.resident.1.expose
    intro c hc
    exact (fr.payload ((List.mem_append.mp hc).elim (Chain.hasPayload pre.roots.leftSource.cells)
      (Chain.hasPayload pre.roots.rightSource.cells))).2
  · intro p hp
    obtain ⟨j,slot,_⟩ := open_.2 p hp
    exact ⟨j,slot⟩

theorem OpenPair.attach (old : OpenPair D h x y) (fr : BatchFrame x.heap k slots xs)
    (left : Loose x slots xs) (right : Loose y slots xs) :
    OpenPair D h (x.movedTo k) (y.movedTo k) := by
  obtain ⟨a,l⟩ := attach_one fr old.pair.left old.left left
  rw [old.pair.same] at fr
  obtain ⟨b,r⟩ := attach_one fr old.pair.right old.right right
  refine ⟨⟨a,b,rfl,old.pair.private_,old.pair.leftBases,old.pair.rightBases,?_,?_⟩,
    l,r,old.first,old.second⟩
  · intro p hp
    obtain ⟨i,s,f,_⟩ := l.2 p hp
    exact ⟨i,s,f⟩
  · intro p hp
    obtain ⟨i,s,f,_⟩ := r.2 p hp
    exact ⟨i,s,f⟩

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
