module

public import DCH.JoinDelete.ExtractorRouteShared
import Mathlib.Tactic

/-! A physical call leaves both sites usable and every reported shell outside the second site. -/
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

variable {ans : CallResult Cache}
local notation "step_" => Returned D x.frame x.dir x.l x.r x.current x.manager x.slots e a fields z u t i ans
local notation "after_" => (updated x e a fields z)

theorem packet_free (call : step_) (ok : Pair D x y)
    (head_ : t.reg 0=head xs) (chain : Chain t.heap 1 xs) {j : ℕ}
    (hit : j∈xs.map Cell.addr) : y.free j := by
  by_contra used
  have live := private_live ok.right used
  have off := (ok.private_ j).resolve_right used
  obtain ⟨reg,es,ready,allocated⟩ := call.executed.issued
  have occupied := allocated xs head_ chain j hit
  rw [call.executed.input] at ready occupied
  have live' : j∈x.current.heap.keys := by change j∈x.heap.keys;rw [ok.same];exact live
  obtain ⟨reg',es',before,agree⟩ := ok.left.physical.resident.1.expose
  exact Paper.Refresh.external_of_ready before (External.actual before agree off)
    _ _ _ _ _ _ ready (occupied.resolve_left (not_not.mpr live'))

theorem updated_slots (call : step_) (ok : Pair D x y) :
    Visible after_ (y.movedTo z.heap) := by
  intro q vis
  by_cases prior_ : q∈x.input.visible
  · obtain ⟨j,pub,off⟩ := ok.leftSlots q prior_
    exact ⟨j,(call.executed.survives prior_ pub).1,off⟩
  have news : q∈e.output x.input := List.mem_filter.mpr
    ⟨by rw [←call.executed.update];exact vis,decide_eq_true prior_⟩
  obtain ⟨k,xs,⟨_,stored⟩,_,head_,chain,pts,refs,fresh⟩ := call.packet.contents
  obtain ⟨c,in_,rfl⟩ := List.mem_map.mp (pts ▸ news)
  have fresh_ := fresh c.addr (List.mem_map_of_mem in_)
  have row := (refs c in_).2
  rw [call.executed.output] at row
  exact ⟨c.addr,⟨external_of_transfer stored fresh_,row⟩,
    packet_free call ok head_ chain (List.mem_map_of_mem in_)⟩

theorem updated_bases (call : step_) (ok : Pair D x y)
    (roots : ∀q∈e.packet,D.base q≠y.dir) :
    Bases D after_ y.dir := by
  intro p hp
  by_cases mem : p∈e.packet
  · exact roots _ mem
  change p∈z.input.points at hp
  rw [call.executed.update] at hp
  exact ok.leftBases _ (was hp mem)

theorem together (call : step_) (ok : Pair D x y)
    (roots : ∀q∈e.packet,D.base q≠y.dir) :
    Pair D after_ (y.movedTo z.heap) :=
  ⟨call.fresh.widen,other call ok,rfl,remains (y:=y) call ok,updated_bases (y:=y) call ok roots,ok.rightBases,
    updated_slots call ok,other_slot call ok⟩

theorem input_roots (call : step_) :
    ∀q∈e.packet,D.base q≠x.dir := by
  have safe := (call.executed.eligible.receive call.executed.old).2
  intro q hq eq
  exact safe q hq (List.mem_cons.mpr (.inl eq))

theorem bases_self (call : step_) (good : Bases D x x.dir) :
    Bases D after_ x.dir := by
  intro p hp
  by_cases mem : p∈e.packet
  · exact input_roots call p mem
  change p∈z.input.points at hp
  rw [call.executed.update] at hp
  exact good _ (was hp mem)

theorem news_roots (e : Request) (good : Bases D x dir)
    (roots : ∀q∈e.packet,D.base q≠dir) :
    ∀q∈e.output x.input,D.base q≠dir := by
  intro q hit
  have now : q∈(e.next x.input).points :=
    upperVertices_subset _ (mem_upperChain.mp (List.mem_filter.mp hit).1)
  by_cases mem : q∈e.packet
  · exact roots _ mem
  · exact good _ (was now mem)

/-- A caller can read the actual output as the argument packet in
its current frame. The pointer in register zero is reused as-is. -/
theorem feed (call : step_) (ok : Pair D x y)
    (roots : ∀q∈e.packet,D.base q≠y.dir) :
    Packet D (y.movedTo z.heap).frame (e.output x.input) (t.reg 0) := by
  obtain ⟨k,xs,_,_,hd,chain,pts,refs,_⟩ := call.packet.contents
  have usable (j) (hit : j∈xs.map Cell.addr) := packet_free call ok hd chain hit
  rw [call.executed.output] at chain
  rw [hd]
  exact (other call ok).receive chain pts (fun _ hx => (refs _ hx).1) usable
    (news_roots e ok.leftBases roots)

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
