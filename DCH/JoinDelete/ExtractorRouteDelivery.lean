module

public import DCH.JoinDelete.ExtractorRouteStable
import Mathlib.Tactic

/-! Each returned shell lies outside the entire caller frame and both private representations. -/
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

variable {ans out : CallResult Cache} {x' y' : Site} {j : ℕ} {v : Local}
local notation "call_" => Step D x e u t i x' ans


structure Delivered (x y : Site) (D : Physical.Directory) (k : Storage)
    (points : List Point) (arg : Word) (xs : List Cell) : Prop where
  chain : Chain x.heap 1 xs
  head_ : arg=head xs
  data : xs.map Cell.point=points
  unique : (xs.map Cell.point).Nodup
  names : ∀c∈xs,c.base=D.base c.point
  published : PublishedAt k x y xs

theorem Step.delivery (call : call_) (ok : Pair D x y) :
    ∃xs, Delivered x' (y.movedTo x'.heap) D x.frame (e.output x.input) (t.reg 0) xs := by
  obtain ⟨a,fields,z,act,rfl⟩ := call
  obtain ⟨k,xs,⟨_,stored⟩,_,head_,chain,pts,refs,fresh⟩ := act.packet.contents
  refine ⟨xs,?_,head_,pts,?_,fun c hc => (refs c hc).1,?_⟩
  · rw [act.executed.output] at chain
    exact chain
  · rw [pts]
    apply List.Nodup.filter
    exact (upperChain_increasing _).imp (fun lt eq => lt.ne (congrArg Prod.fst eq))
  · intro q hq
    have mem := List.mem_map_of_mem (f:=Cell.addr) hq
    have rd := (refs q hq).2
    rw [act.executed.output] at rd
    refine ⟨⟨external_of_transfer stored (fresh q.addr mem),rd⟩,packet_free act ok head_ chain mem,?_⟩
    intro live
    obtain ⟨hit,off⟩ := caller_keys.mp live
    obtain ⟨reg,es,ready,allocated⟩ := act.executed.issued
    have used := allocated xs head_ chain _ mem
    rw [act.executed.input] at ready used
    obtain ⟨_,_,before,agree⟩ := ok.left.physical.resident.1.expose
    exact Paper.Refresh.external_of_ready before (External.actual before agree off)
      _ _ _ _ _ _ ready (used.resolve_left (not_not.mpr hit))

theorem Step.survivor (call : call_) (hit : p∈x.input.visible) (slot : x.Slot p j) :
    x'.Slot p j := by
  obtain ⟨_,_,_,act,rfl⟩ := call
  exact (act.executed.survives hit slot).1

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
