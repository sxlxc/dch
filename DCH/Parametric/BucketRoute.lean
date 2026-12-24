module

public import DCH.Parametric.BucketOwner
import Mathlib.Tactic

/-! Dispatch an optional owner address to the resident chart on the same heap. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BucketMemory.Native
open PointerMachine HeapFrame Merger.Physical.BridgeCode Parametric Incidence
open Registry.Native (Directory)
open ResidentFleet (Slot)
open Incremental.ResidentBase (legal)
open scoped Classical

def route (erase : Bool) : Routine 39 6 := .seq 38 ((assign (.clear 38) : Code).code 38)
  (.branch (.equal 1 38) (.skip 39 6) (change erase))

def routed (hp : VerticalHeap H cost) (point : ℕ→Point) (db : State H) (erase : Bool) (i : ℕ) : Option ℕ→State H
  | none => db
  | some u => editState hp point db erase i u

def roomCost (m : ℕ→Slot) (page : ℕ→ℕ) (erase : Bool) (d : Option ℕ) :=
  d.elim 0 (fun u => SecondaryHeader.epochPrice erase (m (page u)).image.points.card)
def roomPeak (m : ℕ→Slot) (page : ℕ→ℕ) (d : Option ℕ) :=
  d.elim 0 (fun u => 7+6*(m (page u)).image.points.card)

structure Transition (c : Registry.Native.Directory) (e : Registry.Native.Extra) (D : Finset ℕ)
    (page : ℕ→ℕ) (point : ℕ→Point) (h k : Rows 6) (m b : ℕ→Slot) (db : State H) : Prop where
  joint : Joint c e D page point k db.links b
  aligned : Aligned c page b db
  frame : ResidentFleet.Frame h k (area c D m) (area c D b)
  headers : ∀r,(b r).header=(m r).header
  pages : ∀r∈D,k.lookup r=h.lookup r
  extents : ResidentCommands.sidecars h k D m
  dormant : ∀r,(∀u,Ref.head u∈c.nodes.live → r≠page u) → b r=m r
  descriptors : ∀r∈c.nodes.live,k.lookup (c.nodes.address r)=h.lookup (c.nodes.address r)

theorem route_runs (s : Mem) {hp : VerticalHeap H cost} {c e D page point db m i}
    (old : Joint c e D page point s.heap db.links m) (align : Aligned c page m db)
    (valid : Valid hp point db) (line : Ref.line i∈c.nodes.live) (erase : Bool) (d : Option ℕ)
    (room : Registry.Native.Room c d) (ok : ∀u,d=some u → legal erase (point i) (contents db u))
    (ptr : s.reg 0=.ptr (c.nodes.address (.line i))) (dest : s.reg 1=Registry.Native.page c d) :
    ∃t b k,(route erase).Runs s t k (s.size+roomPeak m page d) ∧
      Transition c e D page point s.heap t.heap m b (routed hp point db erase i d) ∧
      k+ResidentFleet.assets D b≤ResidentFleet.assets D m+roomCost m page erase d+183 := by
  let a := s.put 38 .nil
  have init := ((assign (.clear 38) : Code).sound 38 (s:=s) (t:=a) (by rfl)).1
  cases d with
  | none =>
    have test : (Comparison.equal 1 38).target a=some true := by simp [Comparison.target,a,Store.put,dest,Registry.Native.page,Incidence.Native.ownerWord]
    have branch_ := Routine.branch_runs (P:=Routine.skip 39 6) (Q:=change erase) test (Routine.skip_runs a)
    have full := Routine.seq_runs 38 init branch_
    exact ⟨a,m,3,full.mono (by decide) (by change max s.size (max s.size s.size)≤s.size+0;omega),
      ⟨old,align,⟨rfl,fun _ _ _ => rfl⟩,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩,by simp [roomCost];omega⟩
  | some u =>
    have hu := room u rfl
    have allowed := ok u rfl
    have sem := congrArg Prod.fst (align.slots u hu)
    change (m (page u)).image.points=contents db u at sem
    obtain ⟨t,b,k,step⟩ := change_runs a old hu line erase (by rw [sem];exact allowed) ptr dest
    have test : (Comparison.equal 1 38).target a=some false := by simp [Comparison.target,a,Store.put,dest,Registry.Native.page,Incidence.Native.ownerWord]
    have branch_ := Routine.branch_runs (P:=Routine.skip 39 6) (Q:=change erase) test step.run
    have full := Routine.seq_runs 38 init branch_
    exact ⟨t,b,k+3,full.mono (by change 1+1+(k+1)≤_;omega)
      (by change max s.size (max s.size (s.size+7+6*_))≤s.size+(7+6*_);omega),
      ⟨step.joint,Aligned.after valid align step hu allowed,step.frame,step.headers,step.pages,step.extents,fun j hj => step.other j (hj u hu),step.descriptors⟩,by
        have h := step.price;change k+3+_≤_+SecondaryHeader.epochPrice erase _+183;omega⟩

end DCH.IntervalTree.BucketMemory.Native
