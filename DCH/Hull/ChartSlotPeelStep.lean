module

public import DCH.Hull.ChartSlotPeelProtect
import Mathlib.Tactic

/-! Erase one designated old locator and pass the surviving extractor cursor forward. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
open PointerMachine HeapFrame Parametric Kinetic
open Outer (Block)
open JoinDelete.Physical
open Merger.Physical (Cell head Extends Base)
open Merger.Physical.SourceSplice (Thread Extends.read Chain.hasPayload)
open Merger.Physical.SharedHandle.Retained (read_live)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Fragment Program)
open Lift (Kept)
open Upward (roundPacket Shipment prepaid)
open Cleanup (Bill Issued History)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K : Rows 9} {i j node n : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {ranks : Finset ℕ}
  {A B X Y P Q R : List Cell} {S T L : Finset Point} {p : Point} {x y z : Cell}
  {s t u : Machine} {m k frame : Rows 6} {mate next : ℕ → ℕ}

variable {xs : List (Finset Point)} {work : ℕ}

open Cleanup (Guard guarded guard_ guarded_exec test Safe)

def fetch : Fragment := ops [.read 0 1 33,.read 0 3 2,.read 0 0 0]
def resume : Fragment := .seq (assign (.copy 33 0)) guard_
def body : Descent.Program := .seq 0 (fetch.code 0) (.seq 0 roundPacket (resume.code 0))
def loop : Descent.Program := .repeatWhile test 0 body

structure Walk (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (node : ℕ) (frame : Rows 6)
    (A X Y : List Cell) (l : Block rep) (s : Machine) (H : Rows 9) (m : Rows 6)
    (mate : ℕ → ℕ) : Prop where
  family : Family hs ranks ∅ d H l node A
  joined : 1<l.weight
  ok : Descent.Ready s H mate m frame
  closed : Lift.Closed H
  tape : Copy H X Y
  sub : X⊆A
  once : (X.map Cell.point).Nodup
  guarded_ : Guard s
  pos : s.reg 0=head Y
  nil : s.reg 34=.nil
  root : s.reg 4=.ptr node
  zero : s.reg 8=.nil

theorem Walk.contains (st : Walk hs ranks d node frame A (x::X) (y::Y) l s H m mate) :
    x.point∈l.lines := by
  apply upperVertices_subset _ (mem_upperChain.mp _)
  rw [←st.family.current.hull.points]
  exact List.mem_map_of_mem (st.sub List.mem_cons_self)

def fetched (s : Machine) (x : Cell) (Y : List Cell) :=
  ((s.put 33 (head Y)).put 2 (.ptr x.addr)).put 0 (.ptr x.base)

theorem Walk.fetch_runs (st : Walk hs ranks d node frame A (x::X) (y::Y) l s H m mate) :
    let a := fetched s x Y
    (fetch.code 0).Runs s a 6 s.size ∧ Descent.Ready a H mate m frame ∧
      a.reg 0=.ptr (d.base x.point) ∧ a.reg 2=.ptr x.addr := by
  have pos : s.reg 0=.ptr y.addr := st.pos
  have name := st.family.current.hull.handles _ (st.sub List.mem_cons_self)
  cases st.tape with
  | cons row edge link _ _ =>
    obtain ⟨u,found,eq⟩ := Option.map_eq_some_iff.mp edge
    obtain ⟨r,hit,lo⟩ := (st.ok.packed_.at_ _ _ found).low
    have base : r 0=.ptr x.base := (lo 0).trans (eq.trans (congrArg Word.ptr row.base))
    have next_ : r 1=head Y := (lo 1).trans (show u 1=head Y by simpa [FingerTree.Code.read,found] using link)
    have old : r 3=.ptr x.addr := (lo 3).trans (show u 3=.ptr x.addr by
      simpa [FingerTree.Code.read,found] using row.ref)
    have ev : fetch.exec s=some (fetched s x Y) := by
      simp [fetch,ops,Script.exec,Atom.exec,Store.put,fetched,pos,st.ok.lookup hit,base,next_,old]
    exact ⟨(fetch.sound 0 ev).1,
      ⟨st.ok.heap,st.ok.dis,st.ok.packed_,st.ok.release⟩,congrArg Word.ptr name,rfl⟩

def resumed (s : Machine) := guarded (s.put 0 (s.reg 33))

theorem resume_runs (s : Machine) : (resume.code 0).Runs s (resumed s) resume.cost s.size ∧
    Guard (resumed s) := by
  obtain ⟨go,ready⟩ := guarded_exec (s.put 0 (s.reg 33))
  exact ⟨(resume.sound 0 go).1,ready⟩

set_option maxHeartbeats 600000 in
theorem Walk.step (st : Walk hs ranks d node frame A (x::X) (y::Y) l s H m mate) :
    ∃t J k next Z,∃r : Block rep,∃b : Bill,body.Runs s t (b.time+46) (s.size+b.space) ∧
      Safe s t ∧ t.reg 35=s.reg 35 ∧ t.reg 36=s.reg 36 ∧ Kept H m mate J k next ∧
      Cleanup.Issued hs ranks d node H J b ∧ b.point=x.point ∧ b.source=l.lines ∧
      2^b.sets.length=l.weight ∧ r.lines=l.lines.erase x.point ∧ r.weight=l.weight ∧
      (∀{U V}, Copy H U V → Copy J U V) ∧ Retained H J ∧ Walk hs ranks d node frame Z X Y r t J k next := by
  let a := fetched s x Y
  obtain ⟨begin_,ok,base,slot⟩ := st.fetch_runs
  obtain ⟨n,t,k,J,next,xs,time,Z,run,ready,kept,closed_,receipt,post,high,remains,_,_,_,depth,_⟩ :=
    Prepare.Operand.Index.nested_runs (src:=a) st.family st.joined (st.sub List.mem_cons_self)
      rfl ok st.closed base slot
  let r := ((BlockState.primary hs).erase l x.point).ret
  have ids : r.lines=l.lines.erase x.point :=
    (BlockState.primary hs).erase_set _ _ st.contains

  let b : Bill := ⟨x.point,l.lines,xs,time⟩
  have ran : roundPacket.Runs a t time (a.size+b.space) := by
    change roundPacket.Runs a t time
      (a.size+14*Upward.reports x.point xs+2*(JoinDelete.newlyVisible l.lines r.lines).length)
      at run
    rw [ids,Nat.add_assoc] at run
    exact run
  obtain ⟨end_,guarded_⟩ := resume_runs t
  have command := Routine.seq_runs 0 begin_ (Routine.seq_runs 0 ran end_)
  have protect {U V} (tape : Copy H U V) : Copy J U V := tape.keep st.closed receipt
  have tail_ : Copy H X Y := by cases st.tape;assumption
  obtain ⟨head_,once⟩ := List.nodup_cons.mp st.once
  refine ⟨resumed t,J,k,next,Z,r,b,command.mono ?_ ?_,?_,receipt.saved 35 (by simp),receipt.saved 36 (by simp),kept,
    ⟨x,n,a,t,receipt,ran,rfl,base,slot⟩,rfl,rfl,depth,ids,
    (BlockState.eraseCall hs _ _).property.weight,protect,(by intro i h f ne w rd;exact dormant_row receipt st.closed h ne rd),post,high,
    ⟨ready.heap,ready.dis,ready.packed_,ready.release⟩,closed_,protect tail_,?_,once,
    guarded_,receipt.saved 33 (by simp),(receipt.saved 34 (by simp)).trans st.nil,
    receipt.output.header,receipt.clear⟩
  · have rc : resume.cost≤24 := by decide
    dsimp only [b]
    omega
  · have size : a.size=s.size := rfl
    have sub := ran.output_size
    omega
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> exact receipt.saved _ (by simp)
  intro z hz
  exact remains z (st.sub (.tail _ hz)) (fun eq => head_ (List.mem_map.mpr ⟨_,hz,eq⟩))

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
