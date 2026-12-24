module

public import DCH.JoinDelete.ExtractorRoutePass
import Mathlib.Tactic

/-! Replacing at the upper node with the report just produced at the lower node, using a caller-saved parent locator. -/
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

open Merger.Physical.BridgeCode (exclusive)
variable {ans out : CallResult Cache} {x' y' : Site} {j : ℕ} {v : Local}

theorem saved_slot (ok : Pair D x y) (call : Step D x e u t i x' ans)
    (saved : y.Slot e.point j) (off : x.free j) :
    (y.movedTo t.heap).Slot e.point j := by
  have rd : FingerTree.Code.read x.heap j 3=some (.ptr (y.handle e.point)) := by
    rw [ok.same];exact saved.field
  obtain ⟨a,fields,z,call,rfl⟩ := call
  rw [call.executed.output]
  refine ⟨saved.external,SourceSplice.Extends.read (frame_step call).1 ?_⟩
  change FingerTree.Code.read x.frame j 3=some (.ptr (y.handle e.point))
  unfold FingerTree.Code.read
  rw [show x.frame.lookup j=x.heap.lookup j from caller_lookup off]
  exact rd

theorem follow (ok : Pair D x y) (call : Step D x e u t i x' ans)
    (saved : y.Slot e.point j) (off : x.free j)
    (self : Bases D x x.dir) (roots : ∀q∈e.packet,D.base q≠y.dir)
    (legal : LegalReplace y.input d e.point (e.output x.input))
    (next : exclusive (y.input.replace d e.point (e.output x.input))) :
    ∃v y' out, Step D (y.movedTo t.heap) (parent x e d t) (nextEntry t j) v j y' out ∧
      Pair D (x'.movedTo v.heap) y' := by
  have pub := saved_slot ok call saved off
  obtain ⟨a,fields,z,lower,rfl⟩ := call
  have pair := (together lower ok roots).flip
  have rel : t.heap=z.heap := lower.executed.output
  have pkt := feed lower ok roots
  have valid : Valid D (y.movedTo t.heap) := by rw [rel];exact pair.left
  rw [←rel] at pkt
  obtain ⟨_,heap,pos,head_⟩ := pass_runs t j
  obtain ⟨b,table,w,v,out,upper⟩ :=
    Routed.replace (e:=parent x e d t) valid legal next pkt pub pos head_ heap
  have mid : Pair D (y.movedTo t.heap) (updated x e a fields z) := by rw [rel];exact pair
  have done_ := together upper mid (news_roots (dir:=x.dir) e self (input_roots (x:=x) lower))
  refine ⟨v,_,out,⟨b,table,w,upper,rfl⟩,?_⟩
  rw [upper.executed.output]
  exact done_.flip

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
