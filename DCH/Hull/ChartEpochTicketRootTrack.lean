module

public import DCH.Hull.ChartEpochTicketRootQueue
public import DCH.Hull.ChartSlotOwnerPinSoloGuard
public import DCH.Hull.ChartEpochTicketBorrow
import Mathlib.Tactic

/-! After publication the point registry and all index rows remain accessible at the same addresses. The commands occupy protected rows disjoint from the resident index. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}

variable {scope : Option (Finset ℕ)}

open Slot.Primary.Lift
open Buckets (Config)
open Buckets.Lines (Bench)
variable {W : Epoch.Registry.Wiring K} {a : State hs hp j} {cr : ℕ}
  {s t : Memory K 6} {h frame : Rows 6} {p : Point}


variable {Z : Bank P.wiring} {m : Store K 6}


open Buckets.Lines (Outside Contacts)
open Epoch.Group
variable {full : Bench} {after : Rows 6}


variable {cmd : SCall} {cs : List SCall} {links : Buckets.Lines.Links}
  {G : Driver K} {Y : Bank W} {idx : IndexState hp}

open Buckets (Fleet)
open IntervalTree.BucketMemory.Native (Joint Aligned Transition roomPeak roomCost)
open IntervalTree.BucketMemory (Valid Distinct)
variable {c : Config} {i l : ℕ} {f g : Fleet} {k : Rows 6} {r : Driver.Row}

open Buckets.Lines (Restored SeparateAt Returned Intact)
open BucketMemory.Native.Historical (Preserves)
variable {td : TicketTree.Directory} {xs : List ℕ}
  {w book z newBook outer inner : Rows 6}
  {H M : Rows 9} {mate next : ℕ→ℕ} {fb : Option FallbackRow} {A : ArchiveRows}
open JoinDelete (inputsAt)
variable {dir : JoinDelete.Physical.Directory} {table : Slot.Table (epochHeight j)}
  {ids : List ℕ} {x : Rows 6} {name : Point → ℕ}

open Slot.Primary
open SingletonEdit.Join (potential)
variable {big : 256≤j} {live : p∈a.data.live}


open Grove.Upward
open JoinDelete.ReplyPath (remaining)
variable {n price : ℕ} {ys : List (Finset Point)} {u : Memory K 6}

theorem Bank.track_gather (Z : Bank W) {v : Roster.Image a} {addr : Address → ℕ} (old : W.Entry a v addr td a.book ⟨t.extra,h⟩ scope)
    (stable : Buckets.Lines.Intact h after td v.live) (level : Header.Level ((Z.gather u).reg 5) j)
    (hold : ∀i,(∀l,Z.saved l≠i) → u.extra i=t.extra i) :
    Tracked W a v addr td ⟨u.extra,after⟩ := by
  obtain ⟨index,live⟩ := records old stable
  have eq : (W.saved ⟨u.extra,after⟩).reg=(W.saved ⟨t.extra,h⟩).reg := by
    funext i
    exact hold (W.bank (Fin.castAdd 1 i)) (fun l => (Z.outside l _).symm)
  refine ⟨?_,?_,live,?_,index,index.index,?_,?_⟩
  · change Header.Level (u.extra W.header.level) j
    rw [←Z.level]
    change Header.Level (u.reg (Z.route 5)) j at level
    rw [Z.private_ _ (by decide) (by decide) (by decide)] at level
    exact level
  · change Header.Count (u.extra W.header.live) _
    rw [hold _ Z.count]
    exact old.mounted.count
  · change u.extra W.header.points=_
    rw [hold _ Z.points]
    exact old.mounted.first
  · unfold TicketTree.Numbers;rw [eq];exact old.book.count
  · rw [eq];exact old.book.root_


def Bank.PreparedQueue (Y : Bank W) (a : State hs hp j) (p : Point) (big : 256≤j)
    (live : p∈a.data.live) (t : Memory K 6) (frame : Rows 6) (c : Config) (f : Fleet)
    (A : ArchiveRows) :=
  let b := (a.erase p big live).ret
  ∃after v addr td w book H mate fb,
    t.heap=after ∪ frame ∧ after.Disjoint frame ∧
    Tracked W b v addr td ⟨t.extra,after⟩ ∧
    Residents (hp:=hp) c f a.data.idx after w book td v.live ∧
    Protected A after c f w book H mate td v.live (some fb) ∧
    Protected (borrowed A (fixedRows H w mate) fb) after c f w book H mate td v.live (some fb) ∧
    ReadyQueue c (fixedRows H w mate) fb (t.extra (Y.saved 19)) (emitErase a p big live).journal.ret

set_option maxRecDepth 4096 in
theorem Bank.EmittedRoot.prepare
    (delivered : Y.EmittedRoot a p big live s t frame c f scope A n ys price) :
    Y.PreparedQueue a p big live t frame c f A := by
  obtain ⟨v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,k,y,inner,z,entry,moved,heap,away,
    safe,fleet,num,before,off,remote,names,route,hold,mid,node,cell,M,μ,z₁,next,rows,
    ptr,trail,receipt,_,kept,closed,done_⟩ := delivered
  obtain ⟨_,_,_,_,_,_,change⟩ := done_.planted
  have eq : t.heap=rows ∪ (next ∪ inner) := done_.ready.heap
  have apart := done_.ready.dis
  have mod_ := Repointed.of_split before eq apart change.keys
  obtain ⟨i,hit,_⟩ := moved.contacts p (live_tickets a p live)
  obtain ⟨after,cut,contacts,stable⟩ := mod_.restore remote heap away (area entry) hit moved.contacts
  have moved_ := mod_.trim heap away cut.split
  obtain ⟨now,_⟩ := moved_.residents fleet
  have spare := ((outside_more route.kept H mate).trans kept).trans (outside_more done_.kept M μ)
  have protect := moved_.archive safe heap away before eq cut.split ⟨spare.spare⟩
  have nextLevel : Header.Level ((Y.gather t).reg 5) j := by
    change Header.Level ((desk (Y.gather t)).reg 5) j
    rw [show (desk (Y.gather t)).reg 5=mid.reg 5 from done_.pins.level,receipt.saved 5 (by decide)]
    exact level_of_layout route.ready
  have tracked := Y.track_gather entry stable nextLevel hold
  have read : Preserves rows after := by
    intro i row rd
    have mem := Finmap.mem_of_lookup_eq_some rd
    rw [cut.read i (.inl mem),eq,Finmap.lookup_union_left mem,rd]
  have separate : Buckets.Lines.Outside c after rows next td v.live := by
    constructor
    intro l hl
    refine ⟨?_,fun h => cut.away l (.inl h) hl,fun h => cut.away l (.inr h) hl⟩
    have h : l∈t.heap := by
      rcases hl with h|h|h
      · rw [eq];exact Finmap.mem_union.mpr (.inl h)
      · rw [eq];exact Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl h)))
      · have prev := remote.clean l (.inr (.inr h))
        have stable := moved_.survives _ prev.1
          ⟨fun m => moved.ranks.off _ m h,fun m => moved.ranks.cells.apart _ m h⟩
        obtain ⟨r,rd⟩ := Finmap.mem_iff.mp prev.1
        rw [cut.split]
        exact Finmap.mem_union.mpr (.inl (Finmap.mem_of_lookup_eq_some (stable.2.trans rd)))
    obtain ⟨r,rd⟩ := Finmap.mem_iff.mp h
    exact Finmap.mem_of_lookup_eq_some ((cut.read _ hl).trans rd)
  have extra := protect.borrow read ((Finmap.disjoint_union_right ..).mp apart).1 separate now.away
  refine ⟨after,v,addr,td,rows,next,M,μ,r,cut.split,cut.apart,tracked,now,protect,extra,?_⟩
  have actual := done_.queued
  change ReadyQueue _ _ _ (t.reg (Y.route 19)) _ at actual
  rw [Y.private_ _ (by decide) (by decide) (by decide)] at actual
  exact actual

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
