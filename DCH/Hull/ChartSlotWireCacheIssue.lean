module

public import DCH.Hull.ChartSlotWireCacheSolo
public import DCH.Hull.ChartSlotVerticalAdvance
import Mathlib.Tactic

/-! Run the complete packed path from an occurrence on a new two-level join to the real input of a legal singleton Replace. No representation or legality premise on the post-cut heap is required. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical (Extends)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (setField set_keys set_read Thread)
open scoped Classical


variable {H K J : Rows 9} {s t u : Machine} {L R A B X Y Z : List Vertex}
  {x y : Vertex} {d : JoinDelete.Physical.Directory} {i j k n : ℕ} {side : Bool}

open Merger.Physical.SharedHandle.Alignment (locate)
variable {S T : Finset Point} {l r child leaf root dir : ℕ} {p : Point}
  {a b : Descent.Machine} {m frame : Rows 6} {mate : ℕ → ℕ}

structure Issued (q : Mounted H K d S T A B l r child leaf root)
    (x : Vertex) (p : Point) (side : Bool) (J : Rows 9) (a : Descent.Machine) : Prop where
  tables : Reopened q J
  old : ∃u,Descent.Sent d p K J root x.addr 2 u
  waiting : Descent.WaitingAt J d p root x.addr 2 a
  selected : ∃c slot source last,Descent.Site J d p c slot source last
    q.fork.childDir (locate q.fork.lowerCache.entries p) side a
  visible : p∈UpperChain ({p}∪(if side then S else T))
  input : JoinDelete.inputsAt false S T=Descent.input p side (if side then S else T)
  legal : Merger.LegalReplace (JoinDelete.inputsAt false S T) side p []
  same : J.keys=K.keys

theorem Mounted.issue (q : Mounted H K d S T A B l r child leaf root)
    (lhs : Paths H l A) (rhs : Paths H r B)
    (source : Solo H d A B l r p side) (single : (if side then T else S)={p})
    (hx : x∈q.fork.upper) (point : x.point=p)
    (ready : Descent.Ready a K mate m frame)
    (arg : a.reg 0=.ptr (d.base p)) (header : a.reg 1=.ptr root) (slot : a.reg 2=.ptr x.addr) :
    ∃b k J, Descent.firstReturn.Runs a b 87 a.size ∧
      Descent.Ready b J mate k frame ∧ Lift.Kept K m mate J k mate ∧
      Issued q x p side J b ∧ b.reg 11=.ptr x.addr := by
  obtain ⟨path,target⟩ := q.solo source hx point
  have seen : p∈UpperChain (S∪T) := by
    rw [←point,←q.fork.upperHull.points];exact List.mem_map_of_mem hx
  have vis : p∈UpperChain ({p}∪(if side then S else T)) := by
    rw [←single];cases side <;> simpa [Finset.union_comm] using seen
  have input : JoinDelete.inputsAt false S T=Descent.input p side (if side then S else T) := by
    cases side
    · change S={p} at single;rw [single];rfl
    · change T={p} at single;rw [single];rfl
  have legal : Merger.LegalReplace (JoinDelete.inputsAt false S T) side p [] := by
    rw [input];exact (Descent.single_legal vis).1
  have payload := (Merger.Physical.SourceSplice.Chain.hasPayload q.parent.level.cells hx).2
  have coords : ∃v,K.lookup (d.base p)=some v ∧ v 0=.scalar p.1 ∧ v 1=.scalar p.2 := by
    unfold Merger.Physical.Base at payload
    rw [q.fork.upperHull.handles _ hx,point] at payload;exact payload
  obtain ⟨b,k,J,run,ok,keep,⟨u,sent⟩,wait,saved,_⟩ :=
    Descent.firstReturn_runs ready path coords arg header slot
  have keys : J.keys=K.keys := by
    obtain ⟨_,_,_,_,writes,_,cut,_⟩ := sent.result
    exact cut.cut.keys.trans writes.keys
  refine ⟨b,k,J,run,ok,keep,⟨q.reopen lhs rhs hx path sent,⟨u,sent⟩,wait,?_,vis,input,legal,keys⟩,saved⟩
  have next := wait
  cases next with
  | next left args pick _ =>
    obtain ⟨dir,handle,entry⟩ := Descent.site args pick
    obtain ⟨rfl,rfl,rfl⟩ := target.unique sent wait entry
    exact ⟨_,_,_,_,entry⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
