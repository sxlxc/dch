module

public import DCH.Hull.ChartSlotOwnerPinSoloCreate
import Mathlib.Tactic

/-! The calling convention for MakeSet and the two-level Join on the same packed heap. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

namespace Owner
open IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
variable {c : Config} {p : Point} {v : Tagged hs hp j} {s : Desk}
  {g : Point → ℕ} {book next after : Rows 6} {slot : Word} {ps : List Point}

open IntervalTree.BucketMemory.Native.Historical (Preserves)
open JoinDelete (inputsAt)
open SingletonEdit

namespace Solo

variable {fb : Fallback} {archive : Rows 6} {t : Desk} {big : 256≤j} {live : p∈v.data.live}
  {J K : Rows 9} {l r child leaf_ root : ℕ} {side : Bool}
  {S T : Finset Point} {A B : List Merger.Physical.Cell} {fork : Wire.Mounted J H d S T A B l r child leaf_ root}


variable {a b : BlockState.Store rep} {v₁ v₂ : Word} {mass : Rows 6} {first : Word}


/-- Port 10 holds the sibling and port 22 returns the new singleton. Join
returns the release head in port 17 and the new block handle in port 13. -/
def route (side : Bool) : Script 26 6 :=
  ops [.assignment (.copy (if side then 10 else 22) 12),
    .assignment (.copy (if side then 22 else 10) 15),.assignment (.copy 25 17)]

def bind (side : Bool) : Routine 26 6 :=
  .seq 0 ((route side).code 0) (Lift.fork.bank 8)

def buildPair (side : Bool) : Routine 26 6 :=
  .seq 0 (compile makeLeaf) (bind side)

theorem route_runs (s : Host 24) (side : Bool) :
    ∃t : Host 24,((route side).code 0).Runs s t 6 s.size ∧ t.heap=s.heap ∧
      t.reg 12=(if side then s.reg 10 else s.reg 22) ∧
      t.reg 15=(if side then s.reg 22 else s.reg 10) ∧ t.reg 17=s.reg 25 := by
  let t := ((s.put 12 (if side then s.reg 10 else s.reg 22)).put 15
    (if side then s.reg 22 else s.reg 10)).put 17 (s.reg 25)
  have ev : (route side).exec s=some t := by
    cases side <;> simp [t,route,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,Function.update]
  exact ⟨t,((route side).sound 0 ev).1,rfl,rfl,rfl,rfl⟩

/-- The protected caller heap is supplied separately so this can be composed
with rank installation, which updates the slots but not the pair. -/
def Installed (s : Host 24) (frame : Rows 6) (J : Rows 9) (d : JoinDelete.Physical.Directory)
    (S T : Finset Point) (p : Point) (side : Bool) (K : Rows 9) (k : Rows 6) (next : ℕ → ℕ) : Prop :=
  s.heap=k ∪ frame ∧ k.Disjoint frame ∧ Release k (s.reg 17) ∧
  Packed K k next ∧ Closed K ∧ Extends J K ∧ Nonempty (Root d K (S∪T) (s.reg 13)) ∧
  ∃A B l r child leaf root,∃origin : Origin J d S T A B l r p side,
    ∃made : Wire.Mounted J K d S T A B l r child leaf root,
      Available origin made k s.heap frame next (s.reg 17) ∧ s.reg 13=.ptr root ∧
      s.reg 12=.ptr child ∧ s.reg 15=.ptr leaf

theorem Origin.bind_runs (hs : Merger.Spec op rep φ C) (s : Host 24)
    (start : Start s m frame J mate)
    (left : Present a) (right : Present b) (dis : Disjoint a.lines b.lines)
    (q : Root d J a.lines v₁) (u : Root d J b.lines v₂)
    (lhs : (if side then s.reg 10 else s.reg 22)=v₁)
    (rhs : (if side then s.reg 22 else s.reg 10)=v₂)
    (origin : Origin J d a.lines b.lines q.cells u.cells q.node u.node p side) :
    let z := (BlockState.primary hs).join a b
    ∃t k K next,(bind side).Runs s t (948*z.time+7) (s.size+6*z.time) ∧
      948*z.time+Join.potential (inputsAt false a.lines b.lines) ≤ 1494*z.time ∧
      Kept J m mate K k next ∧ Installed t frame J d a.lines b.lines p side K k next := by
  obtain ⟨y,move,eq,lc,rc,spine⟩ := route_runs s side
  let x : Host 16 := Store.base (R:=18) (K:=8) y
  have rel : Release m (x.reg head) := by
    change Release m (y.reg 17)
    rw [spine];exact start.data.release
  obtain ⟨t,k,K,next,go,credit,union,sep,last,kept,pk,cl,ext,_,out,c,e,r,made,ok,hdr,low,leaf⟩ :=
    origin.create_runs hs x (eq.trans start.data.union) start.data.disjoint rel start.data.heap
      start.ready.1 left right dis q u (lc.trans lhs) (rc.trans rhs)
  rw [show ((BlockState.primary hs).join a b).ret.lines=a.lines∪b.lines from
    (BlockState.primary hs).join_set a b dis] at out
  have bank := Lift.fork.bank_runs (Store.extra (R:=18) (K:=8) y) go
  unfold x at bank
  rw [Store.extend_base] at bank
  have cap := move.output_size
  refine ⟨_,k,K,next,(Routine.seq_runs 0 move bank).mono (by omega) ?_,credit,kept,
    union,sep,last,pk,cl,ext,out,q.cells,u.cells,q.node,u.node,c,e,r,origin,made,ok,hdr,low,leaf⟩
  have same : (Store.base (R:=18) (K:=8) y).size=y.size := rfl
  omega


end Solo

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
