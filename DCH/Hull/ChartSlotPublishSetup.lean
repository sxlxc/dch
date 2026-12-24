module

public import DCH.Hull.ChartSlotPublishInsert
public import DCH.Hull.ChartGroupWriterFallback
import Mathlib.Tactic

/-! Lazily initialize an empty rank controller with the first ticket. All five rows are linked into the controller's release list. -/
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

open Buckets (Config)
variable {c : Config}

open IntervalTree.BucketMemory.Native.Historical (Preserves)
open IntervalTree.Sentinels.Symbolic.RecordKeys (Row)
open Merger.Physical.BridgeCode (Script Atom ops assign)
variable {k z : Rows 6} {p : Point} {v : Tagged hs hp j}
  {fb : IntervalTree.Sentinels.Symbolic.RecordKeys.Row}

variable {g : Rows 6} {K : Rows 9} {next : ℕ → ℕ} {s t : Desk}

def keepPoint : Note := ops [.assignment (.copy 0 31),
  .assignment (.copy 1 34),
  .assignment (.copy 32 2),.assignment (.clear 3),.assignment (.clear 4)]
def returnCuts : Note := ops [.assignment (.copy 10 35),
  .assignment (.copy 7 36),
  .assignment (.copy 31 0),
  .assignment (.copy 34 1)]

def saveArguments (s : Desk) := ((((s.put 31 (s.reg 0)).put 34 (s.reg 1)).put 2 (s.reg 32)).put 3 .nil).put 4 .nil
def savedCuts (s : Desk) := ((((s.put 35 (s.reg 10)).put 36 (s.reg 7)).put 0 (s.reg 31)).put 1 (s.reg 34))

def setupCuts : Code37 := .seq 0 (saveRanks.code 0)
  (.seq 0 (keepPoint.code 0) (.seq 0 (Writer.fallback.bank 21)
    (.seq 0 (returnCuts.code 0) (returnRanks.code 0))))

structure Arguments (s t : Desk) : Prop where
  x : t.reg 0=s.reg 0
  y : t.reg 1=s.reg 1
  arg : t.reg 32=s.reg 32
  line : t.reg 33=s.reg 33

set_option maxRecDepth 4096 in
theorem setupCuts_runs (s : Desk) (wait : Waiting v d db ids (handles (ports s)) m ∅ ∅ mate)
    (eq : s.heap=∅ ∪ frame) (dis : (∅ : Rows 6).Disjoint frame)
    (x : s.reg 0=.scalar p.1) (y : s.reg 1=.scalar p.2) (arg : s.reg 32=exponent c p) :
    let r := IntervalTree.Sentinels.Symbolic.RecordKeys.Row.ofPoint c.tag p
    ∃t k,setupCuts.Runs s t 182 (s.size+5) ∧ Arguments s t ∧
      Waiting v d db ids (handles (ports t)) m k ∅ mate ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧ StaticRows k ∅ k mate ∧ Bookends c k r t := by
  obtain ⟨o,roots,old⟩ := wait
  have rel : Release ∅ (s.reg 25) := by
    rw [←show o.reg 25=s.reg 25 from congrFun roots 5]
    exact old.start.data.release
  let a := savedRanks s
  let b := saveArguments a
  have ev : keepPoint.exec a=some b := rfl
  let r := IntervalTree.Sentinels.Symbolic.RecordKeys.Row.ofPoint c.tag p
  obtain ⟨u,k,make,done_,ext,top,bot⟩ :=
    Writer.fallback_runs (fb:=r) c (b.base (R:=16) (K:=21)) ⟨eq,dis,rel⟩ x y arg
  let l : Desk := u.extend (b.extra (R:=16) (K:=21))
  have bank := Writer.fallback.bank_runs (b.extra (R:=16) (K:=21)) make
  rw [Store.extend_base] at bank
  have back : returnCuts.exec l=some (savedCuts l) := rfl
  let t := restoredRanks (savedCuts l)
  have full := Routine.seq_runs 0 (shelved s).1 (Routine.seq_runs 0 (keepPoint.sound 0 ev).1
    (Routine.seq_runs 0 bank (Routine.seq_runs 0 (returnCuts.sound 0 back).1 (restored (savedCuts l)))))
  have cap : l.size≤s.size+5 := make.output_size
  have saved : Saved o (ports t) :=
    ⟨(congrFun roots 0).symm,(congrFun roots 1).symm,(congrFun roots 2).symm,
      (congrFun roots 3).symm,(congrFun roots 4).symm⟩
  refine ⟨t,k,full.mono le_rfl ?_,⟨rfl,rfl,rfl,rfl⟩,old.resume ext done_.release saved,
    done_.heap,done_.apart,⟨fun _ _ h => h,?_⟩,⟨top,bot⟩⟩
  · change max s.size (max s.size (max (s.size+5) (max l.size l.size)))≤_
    omega
  · simp [Outside,Finmap.mem_iff]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
