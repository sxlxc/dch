module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowInitial
import Mathlib.Tactic

/-! Retain the two exterior lengths as a combined offset in the pre-update root count. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
open PointerMachine HeapFrame Parametric Outer Catalog Kinetic Epoch.Group Group.Native IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
open IntervalTree.BucketMemory.Native.Historical (Preserves)
open scoped Classical
namespace Marker
variable {g : Point → ℕ} {ps xs ys : List Point} {p q : Point} {c : Config}
  {w frame book next after : Rows 6} {s t : Desk} {piece : Piece} {pieces_ : List Piece}
  {head_ tag : Word} {fb : Fallback} {x : Fin 6 → Word}

open Writer.Window (PatchAt CursorAt)
open Buckets.PairPage (mask)
open JoinDelete (newlyVisible)
open Buckets.Packet (LineStack)
open Kinetic.Tournament
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {D : ℕ → ℕ} {V : Type} {hp : VerticalHeap V D} {j : ℕ}
  {v : Tagged hs hp j} {live : p∈v.data.live} {big : 256≤j}
  {before after_ : List Point} {A : Finset ℕ} {origin : Desk}

open Merger.Physical.SourceSplice (nextAt Links)
variable {m : Rows 6} {loc : Point → ℕ} {H : Rows 9} {mate : ℕ → ℕ}
  {d : JoinDelete.Physical.Directory} {S : Finset Point} {root : Word}
  {cell : Merger.Physical.Cell} {cs : List Merger.Physical.Cell} {is : List ℕ}

variable {db : Slot.Table (epochHeight j)} {ids : List ℕ}
  {z k : Rows 6} {u : Desk}

def setCount : Note := ops [.read 33 3 9,.read 9 0 9,.read 9 2 9,.read 9 2 9,
  .assignment (.arithmetic .sub 9 5 9),.assignment (.copy 0 8),.assignment (.copy 5 14),
  .assignment (.copy 4 5)]

def prepare : Code37 := .seq 0 (saveRanks.code 0) (.seq 0 locate (setCount.code 0))

theorem prepare_runs (s : Desk) (ok : Lift.Layout c v d db ids s m w H mate (some fb))
    (lay : Layout book w frame s) (old : Pins v db g book m H d)
    (dir : Directory c g book frame v.data.live) (marks : Marked v g book)
    (arg : s.reg 33=incidence c p) (seen : Visible v p live)
    (patch : PatchAt (removedLines v p live) p (rankBudget j) (update v p live) before after_) :
    let z := update v p live
    ∃a,prepare.Runs s a (22*lineCount z.retired+82) s.size ∧ a.heap=s.heap ∧
      a.reg 15=s.reg 25 ∧ Shelved s a ∧ a.reg 33=s.reg 33 ∧
      a.reg 8=priorPtr v p live g book ∧ a.reg 9=.scalar (before.length+after_.length : ℕ) ∧
      a.reg 14=.scalar (lineCount z.retired) ∧
      Writer.PointsOn (packedRows H mate) c w (a.reg 5) (z.retired.flatMap Piece.points++after_) := by
  obtain ⟨u,go,hold,prev,count,src⟩ := initial s ok lay old dir marks arg seen patch
  obtain ⟨_,_,state⟩ := ok.ranks
  obtain ⟨line,read,addr⟩ := dir.origins _ live
  obtain ⟨target,found,slot⟩ := old.position state _ (Slot.target_active v p live) _ seen
  have hr := Slot.target_active v p live
  obtain ⟨row,rd,_⟩ := state.state.ready.pool.table.read _ (state.state.ready.rank.names _ hr)
  obtain ⟨x,h,low⟩ := state.rank.lookup rd
  obtain ⟨v',hit,fields⟩ := (state.start.data.heap.at_ _ _ h).low
  have link : v' 2=(content m db (Slot.target v p live)).block := by
    rw [Group.content,rd,Option.getD_some,←low];exact fields 2
  obtain ⟨i,y,ptr,held,_,length⟩ := Writer.of_counted (A:=packedRows H mate) state.start.data.heap
    (PointsTo.counted (state.roots _ hr)) (fun q hq => (ok.points _ (member (r:=_) hq)).tagged_fixed)
  change y 2=.scalar (UpperChain (removedLines v p live)).length at length
  rw [patch.source,List.length_append,List.length_append] at length
  let a := (((u.put 9 (.scalar (before.length+after_.length : ℕ))).put 8 (u.reg 0)).put 14
    (u.reg 5)).put 5 (u.reg 4)
  have input : u.reg 33=incidence c p := (hold.2 33 (by decide)).trans arg
  have ee : u.heap=s.heap := hold.1
  have ev : setCount.exec u=some a := by
    simp [setCount,ops,Script.exec,Atom.exec,Store.put,input,incidence,ee,lay.resident read,addr,
      lay.lookup found,slot,lay.saved hit,link,ptr,lay.saved held,a,Assignment.eval,Arithmetic.eval,
      length,count,lineCount]
    ring_nf
  have last := (setCount.sound 0 ev).1
  have all_ := Routine.seq_runs 0 (shelved s).1 (Routine.seq_runs 0 go last)
  have cost : Script.cost setCount=16 := rfl
  have sz := go.output_size
  refine ⟨a,all_.mono (by rw [cost];omega) (by omega),ee,hold.2 15 (by decide),
    ⟨hold.2 26 (by decide),hold.2 27 (by decide),hold.2 28 (by decide),hold.2 29 (by decide),
     hold.2 30 (by decide),hold.2 35 (by decide),hold.2 36 (by decide)⟩,
    hold.2 33 (by decide),prev,rfl,count,src⟩

end Marker
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
