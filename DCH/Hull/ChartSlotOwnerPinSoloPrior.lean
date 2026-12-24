module

public import DCH.Hull.ChartSlotOwnerPinSoloShort
import Mathlib.Tactic

/-! Read the pre-update counted stream by the owner handle. Pin every outgoing report to a protected point-card row. -/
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

open Buckets.Packet (LineStack)
variable {u : Desk} {z : Rows 6}

def oldSource : Note := ops [.read 33 3 5,.read 5 0 5,.read 5 2 5,.read 5 1 5]

theorem old_source (s : Desk) (ok : Lift.Layout c v d db ids s m w H mate (some fb))
    (lay : Layout book w frame s) (old : Pins v db g book m H d)
    (origin : Origin c g frame p) (arg : s.reg 33=incidence c p) (seen : Visible v p live) :
    ∃a,(oldSource.code 0).Runs (savedRanks s) a 8 s.size ∧
      a.heap=s.heap ∧ a.reg 15=s.reg 25 ∧ Shelved s a ∧ a.reg 33=s.reg 33 ∧
      Writer.PointsOn (packedRows H mate) c w (a.reg 5) (prior v p live) := by
  obtain ⟨_,_,state⟩ := ok.ranks
  obtain ⟨line,read,addr⟩ := origin
  obtain ⟨target,found,slot⟩ := old.position state _ (Slot.target_active v p live) _ seen
  have hr := Slot.target_active v p live
  obtain ⟨row,rd,_⟩ := state.state.ready.pool.table.read _ (state.state.ready.rank.names _ hr)
  obtain ⟨x,h,low⟩ := state.rank.lookup rd
  obtain ⟨v',hit,fields⟩ := (state.start.data.heap.at_ _ _ h).low
  have link : v' 2=(content m db (Slot.target v p live)).block := by
    rw [Group.content,rd,Option.getD_some,←low];exact fields 2
  obtain ⟨i,y,ptr,held,points,_⟩ := Writer.of_counted (A:=packedRows H mate) state.start.data.heap
    (PointsTo.counted (state.roots _ hr)) (fun q hq => (ok.points _ (member (r:=_) hq)).tagged_fixed)
  let a := (savedRanks s).put 5 (y 1)
  have start : (savedRanks s).reg 33=incidence c p := arg
  have ev : oldSource.exec (savedRanks s)=some a := by
    have ee : (savedRanks s).heap=s.heap := rfl
    simp [oldSource,ops,Script.exec,Atom.exec,Store.put,start,incidence,ee,lay.resident read,
      addr,lay.lookup found,slot,lay.saved hit,link,ptr,lay.saved held,a]
  exact ⟨a,(oldSource.sound 0 ev).1,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,points⟩

theorem extend_layout (old : Lift.Layout c v d db ids s m w H mate (some fb))
    (keep : Preserves w z) (rel : Release z (t.reg 25)) (held : Saved (ports s) (ports t))
    (top : t.reg 35=s.reg 35) (bot : t.reg 36=s.reg 36) :
    Lift.Layout c v d db ids t m z H mate (some fb) := by
  have eq : handles (ports t)=Function.update (handles (ports s)) 5 (t.reg 25) := by
    funext i
    fin_cases i
    · exact held.level
    · exact held.root
    · exact held.lo
    · exact held.hi
    · exact held.release
    · rfl
  obtain ⟨h,fixed,cuts⟩ := old.cuts
  exact ⟨eq.symm ▸ old.ranks.more keep rel,
    ⟨h,fixed.kept ⟨(outside_more keep H mate).spare⟩,cuts.change top bot⟩,
    fun _ hq => (old.points _ hq).more keep⟩

end Solo

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
