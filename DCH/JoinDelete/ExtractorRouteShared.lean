module

public import DCH.JoinDelete.ExtractorRouteSite
import Mathlib.Tactic

/-! Preserving the second merger and the public slots of both after one edit. -/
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

def updated (x : Site) (e : Request) (a : CallResult ResidentState)
    (fields : Port.Table a.state) (z : History.State) : Site :=
  ⟨x.dir,x.l,x.r,z,⟨a.state,fields⟩,successorBook x.current x.manager x.slots e a⟩


variable {ans : CallResult Cache}
local notation "step_" => Returned D x.frame x.dir x.l x.r x.current x.manager x.slots e a fields z u t i ans
local notation "after_" => (updated x e a fields z)

theorem frame_step (call : step_) :
    Extends x.frame z.heap ∧ ∀j∈x.frame.keys,(after_).free j :=
  ⟨call.fresh.physical.ext,call.fresh.physical.private_⟩

theorem remains (call : step_) (ok : Pair D x y) :
    Separated after_ y := by
  intro j
  by_cases off : y.free j
  · exact Or.inr off
  have live : j∈x.heap.keys := ok.same ▸ private_live ok.right off
  exact Or.inl ((frame_step call).2 _ (caller_keys.mpr ⟨live,(ok.private_ j).resolve_right off⟩))

theorem other_slot (call : step_) (ok : Pair D x y) :
    Visible (y.movedTo z.heap) after_ := by
  intro q hit
  obtain ⟨j,slot,off⟩ := ok.rightSlots q hit
  have rd : FingerTree.Code.read x.heap j 3=some (.ptr (y.handle q)) := by rw [ok.same];exact slot.field
  have member : j∈x.frame.keys := caller_keys.mpr ⟨SharedHandle.Retained.read_live rd,off⟩
  refine ⟨j,⟨slot.external,?_⟩,(frame_step call).2 j member⟩
  apply SourceSplice.Extends.read (frame_step call).1
  change FingerTree.Code.read x.frame j 3=some (.ptr (y.handle q))
  unfold FingerTree.Code.read
  rw [show x.frame.lookup j=x.heap.lookup j from caller_lookup off]
  exact rd

theorem other_base (call : step_) (ok : Pair D x y)
    (c : Cell) (mem : c∈y.current.a++y.current.b) :
    Base z.heap c := by
  obtain ⟨reg,es,pre,_⟩ := ok.right.physical.resident.1.expose
  have common : c.point∈y.input.points := by
    have hit := List.mem_map_of_mem (f:=Cell.point) mem
    rw [List.map_append,pre.left,pre.right] at hit
    exact Finset.mem_union.mpr ((List.mem_append.mp hit).imp List.mem_toFinset.mpr List.mem_toFinset.mpr)
  have base : Base x.heap c := by
    rw [ok.same]
    exact ((List.mem_append.mp mem).elim (Chain.hasPayload pre.roots.leftSource.cells)
      (Chain.hasPayload pre.roots.rightSource.cells)).2
  have off := ok.left.base_free base
    (by rw [ok.right.physical.resident.1.bases _ mem];exact ok.rightBases _ common)
  obtain ⟨row,lk,x0,y0⟩ := base
  exact ⟨row,(frame_step call).1 _ _ ((caller_lookup off).trans lk),x0,y0⟩

theorem other (call : step_) (ok : Pair D x y) : Valid D (y.movedTo z.heap) := by
  refine moved ok.right z.heap ?_ (other_base call ok) ?_
  · intro j bad
    have live := private_live ok.right bad
    have free := (ok.private_ j).resolve_right bad
    obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp live))
    have name : x.heap.lookup j=some row := by rw [ok.same];exact lk
    exact ((frame_step call).1 _ _ ((caller_lookup free).trans name)).trans lk.symm
  · intro q hit
    obtain ⟨i,slot,_⟩ := other_slot call ok q hit
    exact ⟨i,slot⟩

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
