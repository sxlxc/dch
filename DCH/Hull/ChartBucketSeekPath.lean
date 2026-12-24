module

public import DCH.Hull.ChartBucketSeekEffect
public import DCH.Hull.ChartBucketCarryHeaders
public import DCH.Hull.ChartBucketSplitRecorded
import Mathlib.Tactic

/-! Enter the symbolic hierarchy's actual search routine on a resident
six-field heap. The return path contains the binary zipper in each
parent, its arity, and its physical page handle. All path records join
a separate temporary arena, with no writes to the resident data. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys
open HierarchySeekMachine (Handles Stored descent steps Stack walkTime)
open BucketMemory.Native.Historical (Preserves SideAt)
open scoped Classical

abbrev width := PageKeyMachine.Width+32
abbrev Mem := Arena.Mem width 4
abbrev Prog := Routine (width+4) 6

def pin (i : Fin 32) := Arena.port (PageKeyMachine.port i)
def phead := Arena.head width
def null_ := Arena.null width
def walk : Prog := Arena.program HierarchySeekMachine.program
def cost (N : ℕ) (x : Key) (k : ℕ) (t : Sentinels.Symbolic.RecordKeys.Tree k) :=
  18*(HierarchySeekMachine.begin_.cost+1+walkTime N x k t)

variable {addr slot : Handles} {fb : Row} {tag : Point→ℕ} {k : ℕ}
    {t : Sentinels.Symbolic.RecordKeys.Tree k} {arg : ℕ} {x : Key} {s u : Mem} {N : ℕ}

structure Found (addr slot : Handles) (fb : Row) (tag : Point→ℕ) (k : ℕ)
    (t : Sentinels.Symbolic.RecordKeys.Tree k) (arg : ℕ) (x : Key) (s u : Mem)
    (ids : List ℕ) : Prop where
  page : u.reg (pin 20)=.ptr (addr 0 (descent x k t []).1)
  leaf : u.reg (pin 19)=.ptr (slot 0 (descent x k t []).1)
  query : u.reg (pin 22)=.ptr arg
  stack : Stack addr (Arena.project u.heap) (u.reg (pin 28)) (descent x k t []).2
  headers : HierarchySeekMachine.Headers.Chain addr (Arena.project u.heap) s.heap.keys (u.reg (pin 28)) (descent x k t []).2
  key : SideAt fb tag u.heap (slot 0 (descent x k t []).1) (.key (descent x k t []).1.2)
  kept : Preserves s.heap u.heap
  managed : Arena.Managed (F:=4) u.heap ids
  rows : ids.toFinset=u.heap.keys\s.heap.keys
  head : u.reg phead=Arena.front ids .nil
  null : u.reg null_=.nil
  count : ids.length=steps x k t
  saved : u.reg (pin 23)=s.reg (pin 23)
  degree : u.reg (pin 26)=s.reg (pin 26)

theorem lifted (limit : PageKeyMachine.clock=N) (s : Mem)
    (good : fb.Valid tag) (input : SideAt fb tag s.heap arg (.key x))
    {next} (tree : Stored addr slot fb tag (Arena.project s.heap) k t next)
    (atNode : s.reg (pin 20)=.ptr (addr k t)) (atSlot : s.reg (pin 19)=.ptr (slot k t))
    (query : s.reg (pin 22)=.ptr arg)
    (first : s.reg phead=.nil) (zero : s.reg null_=.nil) :
    ∃u ids,walk.Runs s u (cost N x k t) (s.size+steps x k t) ∧ Found addr slot fb tag k t arg x s u ids := by
  let a := NavigationArena.viewState s
  obtain ⟨v,h,run,ready,stack,chain,cut,valid,kept,size,save,degree⟩ :=
    HierarchySeekMachine.Headers.descent_runs addr slot fb tag a x k t good input.2 input.1 tree atNode atSlot query
  obtain ⟨u,ids,call,eq,managed,rows,head,null,meta_⟩ :=
    NavigationArena.track_runs HierarchySeekMachine.program allocates s first zero run
  have heap : Arena.project u.heap=v.heap := congrArg PointerMachine.Store.heap eq
  have reg (j) : u.reg (pin j)=v.reg (PageKeyMachine.port j) :=
    congrArg (fun z => z.reg (PageKeyMachine.port j)) eq
  have stable : PageEditMachine.Kept (Arena.project s.heap) (Arena.project u.heap) := by
    rw [heap];exact kept
  have prior := NavigationProtectedRefresh.physical_rows stable meta_
  have prev_size : a.size=s.size := by simp [a,NavigationArena.viewState,PointerMachine.Store.size]
  have new_size : u.size=v.size := by
    simpa only [PointerMachine.Store.size,Arena.project_keys] using congrArg Finset.card (congrArg Finmap.keys heap)
  rw [prev_size,limit] at call
  obtain ⟨page,leaf,arg_,path,_⟩ := ready
  refine ⟨u,ids,call,(reg _).trans page,(reg _).trans leaf,(reg _).trans arg_,?_,?_,?_,prior,managed,rows,head,null,?_,
    (reg _).trans save,(reg _).trans degree⟩
  · rw [heap,reg,show v.reg (PageKeyMachine.port 28)=h from path]
    exact stack
  · rw [heap,reg,show v.reg (PageKeyMachine.port 28)=h from path]
    have keys : a.heap.keys=s.heap.keys := by simp [a,NavigationArena.viewState]
    rw [←keys];exact chain
  · rw [←heap] at cut;exact ⟨cut,valid⟩
  · rw [←List.toFinset_card_of_nodup managed.nodup,rows,Finset.card_sdiff_of_subset (Payload.kept prior)]
    change u.size-s.size=_
    rw [new_size,size,prev_size,Nat.add_sub_cancel_left]

end DCH.Primal.Physical.ChartIndex.Buckets.Seek
