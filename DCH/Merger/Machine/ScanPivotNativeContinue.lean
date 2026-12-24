module

public import DCH.Merger.Machine.ScanPivotNativeOutside
public import DCH.Merger.Machine.ScanPivotNativeMarchCall
import Mathlib.Tactic

/-! The transfer rows carrying newly exposed locators lie outside the next private merger, as do all surviving old slots. Every one of these slots can serve directly as the argument of the next call. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}
variable {w : Memory}
local notation "pivot" => locate es old.point


namespace Compact
open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)

namespace History

structure Advance (D : Physical.Directory) (h : Storage) (s t : Local) (dir l r : ℕ) (A B : List Cell)
    (I : Inputs) (start : Point → ℕ) (d : Bool) (p : Point) (L : List Point)
    (C E : List Cell) (loc : Point → ℕ) : Prop where
  next : Session D h t.heap dir l r C E (I.replace d p L) loc
  size : t.size+2=s.size+2*L.length+(I.report (I.replace d p L)).length
  stable : ∀q∈I.points,loc q=start q
  preserves : ∀q∈I.points,∀j,Published s.heap dir l r A B I start q j →
    Published t.heap dir l r C E (I.replace d p L) loc q j
  output : ((I.report (I.replace d p L)).map loc).map (peek t.heap)=(I.report (I.replace d p L)).map some
  packet : Transfer D t.heap (I.report (I.replace d p L)) (t.reg 0) (publicTable loc t.heap)
    (Stored D dir l r C E (I.replace d p L) loc)
  frame : ∀j∈s.heap.keys,External dir l r A B I start j → t.heap.lookup j=s.heap.lookup j

theorem advance {t : Local} (session : Session D h s.heap dir l r A B I start)
    (ready : Ready m I dir l r A B es)
    (names : ∀q∈(A++B).map Cell.point,locate es q=start q)
    (out : Result D s t dir l r A B es I d p L start loc) :
    ∃C E,Advance D h s t dir l r A B I start d p L C E loc := by
  obtain ⟨C,E,stored,packet,change⟩ := out.resident
  have frame (j) (hj : j∈s.heap.keys) (off : External dir l r A B I start j) :
      t.heap.lookup j=s.heap.lookup j :=
    out.frame _ hj (External.actual ready names off)
  have preserve q (hq : q∈I.points) j (at_ : Published s.heap dir l r A B I start q j) :
      Published t.heap dir l r C E target_ loc q j := by
    have live := Retained.read_live at_.field
    refine ⟨at_.external.preserve live change,?_⟩
    rw [out.stable _ hq,FingerTree.Code.read,frame j live at_.external]
    exact at_.field
  refine ⟨C,E,⟨stored,?_,?_,?_⟩,out.size,out.stable,preserve,out.output,packet,frame⟩
  · intro j row lk
    have old := Finmap.mem_of_lookup_eq_some lk
    exact (frame j (session.ext.keys old) (session.private_ j old)).trans (session.ext j row lk)
  · intro j hj
    exact (session.private_ _ hj).preserve (session.ext.keys hj) change
  · intro q hq
    by_cases previous : q∈I.visible
    · obtain ⟨j,pub⟩ := session.slots _ previous
      exact ⟨j,preserve _ (upperVertices_subset _ (mem_upperChain.mp previous)) _ pub⟩
    obtain ⟨retained,cells,preserved,_,_,_,pts,refs,fresh⟩ := packet.contents
    have member : q∈fresh_ := List.mem_filter.mpr ⟨hq,by simp [previous]⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (pts ▸ member)
    exact ⟨x.addr,external_of_transfer preserved (fresh _ (List.mem_map_of_mem hx)),(refs x hx).2⟩

def program : Routine 10 9 := Init.dispatch March.algorithm

theorem step (session : Session D h s.heap dir l r A B I start)
    (slot : s.reg 0=.ptr i) (entry : Published s.heap dir l r A B I start p i)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (span : p∉L → March.Allowed I target_ p L) :
    ∃t C E loc,program.Runs s t (446+287*L.length+377*(fresh_).length)
      (s.size+2*L.length+(fresh_).length) ∧ Advance D h s t dir l r A B I start d p L C E loc := by
  obtain ⟨reg,es,ready,names⟩ := session.resident.1.expose
  have arg := names _ (points_of_ready ready (upperVertices_subset _ (mem_upperChain.mp legal.exposed)))
  obtain ⟨t,loc,go,out⟩ := Init.dispatch_runs (code:=March.algorithm)
    (cost:=437+287*L.length+377*(fresh_).length) session.resident ready rfl slot
    (by rw [arg];exact entry.field) arg packet legal away
    (fun _ initial arg root pkt => March.runs initial arg root pkt legal away dis private_ span)
  obtain ⟨C,E,done_⟩ := advance session ready names out
  exact ⟨t,C,E,loc,go.mono (by omega) le_rfl,done_⟩

end History

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
