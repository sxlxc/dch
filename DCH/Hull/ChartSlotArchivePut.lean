module

public import DCH.Hull.ChartSlotArchiveClear
import Mathlib.Tactic

/-! Putting the new card on the release spine does not change the immediate successor of any old point base. -/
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


open Buckets
open Buckets.Lines (Bench Code39)
open IntervalTree.BucketMemory.Native (storage loc_mem)
variable {book book' : Rows 6} {g f : Point → ℕ} {T : TicketBook}
  {r : Option FallbackRow} {s t : Bench} {b : Config} {ln : Lines.Links}


variable {td te : TicketTree.Directory} {xs ys : List ℕ} {P : ℕ}
  {u : Bench} {q : Point} {charge : ℕ}
  {past : Grove.Archived rep j} {L : Finset Point} {K : Rows 9} {next : ℕ → ℕ}
  {d' : JoinDelete.Physical.Directory}

open JoinDelete.Physical.SlotSplice.Scratch (same)

theorem put_link (s : Panel)
    (start : Start (panel s) w frame H mate) (ptr : s.reg 3=.ptr (d.base p))
    (loc : Located d H p)
    (arg : s.reg 32=exponent c p) (handle : s.reg 33=incidence c p)
    {z : Panel} {ticks peak : ℕ} (go : putCard.Runs s z ticks peak)
    {a : ℕ} {prior : Slot.Row} (found : w.lookup a=some prior) (off : a≠d.base p) :
    z.heap.lookup a=some prior := by
  let b := d.base p
  obtain ⟨v,hit,x,y⟩ := loc
  obtain ⟨row,read_,fields⟩ := (start.data.heap.at_ _ _ hit).low
  have ex : row 0=.scalar p.1 := (fields 0).trans x
  have ey : row 1=.scalar p.2 := (fields 1).trans y
  have eq : s.heap=w ∪ frame := start.data.union
  have rd : s.heap.lookup b=some row := by
    rw [eq,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some read_),read_]
  let i := s.heap.keys.sup Nat.succ
  have fresh : i∉s.heap := fun hi => Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) hi)
  let item := metadata c p (row 5)
  let k := (w.insert i item).insert b (Function.update row 5 (.ptr i))
  let u : Panel := ⟨Function.update s.reg 24 (.ptr i),s.heap.insert i (fun _ => .nil)⟩
  let t := changed s i (row 5) (k ∪ frame)
  have ev : cardText.exec u=some t := by
    have same : k ∪ frame=(s.heap.insert i item).insert b (Function.update row 5 (.ptr i)) := by
      rw [eq,Finmap.insert_union,Finmap.insert_union]
    unfold t;rw [same];exact write_card s ptr rd fresh ex ey arg handle
  rw [eq,Finmap.mem_union,not_or] at fresh
  have add : Attached w k b i row item := ⟨read_,fresh.1,rfl,rfl⟩
  have alloc_ : (Arena.blankPtr (R:=31) (F:=4) 24).Runs s u 1 (s.size+1) :=
    Arena.blankPtr_runs s 24
  have run := Routine.seq_runs 0 alloc_ (cardText.sound 0 ev).1
  have restored : z=t := same go run
  rw [restored]
  change (k ∪ frame).lookup a=some prior
  have has_ := (add.old (Finmap.mem_of_lookup_eq_some found) off).trans found
  rw [Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some has_),has_]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
