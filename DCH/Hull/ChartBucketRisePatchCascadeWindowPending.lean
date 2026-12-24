module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowOpen
public import DCH.Hull.ChartBucketRisePatchCascadeWindowRelink
public import DCH.Hull.ChartEpochTicketRootPending
import Mathlib.Tactic

/-! Recover the existing buffered controller interface after the bounded publication and marker edit. -/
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

open Slot.Primary.Lift.Owner.Marker

open Slot.Primary
open Grove.Upward
variable {big : 256≤j} {live : p∈a.data.live}

def Bank.WindowWritten (Y : Bank W) (a : State hs hp j) (p : Point) (big : 256≤j)
    (live : p∈a.data.live) (t out : Memory K 6) (frame : Rows 6) (c : Config) (f : Fleet)
    (scope : Option (Finset ℕ)) (A : ArchiveRows)
    (keep : BlockImage j → Prop) :=
  let b := (a.erase p big live).ret
  ∃v addr td dir table ids x w H mate r book g k u inner z,
    W.Entry b v addr td b.book ⟨t.extra,k⟩ scope ∧
    Holds c a dir table ids u x w H mate (some r) book g td v.live ∧
    u.heap=k ∪ frame ∧ k.Disjoint frame ∧
    Protected A k c f w book H mate td v.live (some r) ∧
    Residents (hp:=hp) c f a.data.idx k w book td v.live ∧
    (Y.gather out).reg 37=u.reg 37 ∧ u.heap=w ∪ (book ∪ inner) ∧ w.Disjoint (book ∪ inner) ∧
    Buckets.Lines.Outside c k w book td v.live ∧
    Owner.Directory c g book inner b.data.live ∧
    ∃evidence : Prop,Owner.Marker.Routed a p big live c dir table ids x w z H mate r g book inner (desk (Y.gather t)) evidence ∧
    (∀i,(∀l,Y.saved l≠i) → out.extra i=t.extra i) ∧
    ∃desk₁ node M μ z₁ planted nextBook finalRows,
      (desk (Y.gather t)).reg 1=.ptr node ∧
      node∉x.keys ∧
      Grove.Cleanup.Arrival x dir p H node (Owner.removedLines a p live)
        (desk (Y.gather t)) desk₁ M ∧
      Owner.Solo.Unmoved a p live dir table x H M ∧
      Owner.Solo.LinkedRoot M node ∧
      keep ⟨dir,table,ids,x,finalRows,M,μ,nextBook,g⟩ ∧
      Lift.Kept H z mate M z₁ μ ∧ Lift.Closed M ∧
      Owner.Marker.Enqueued a p big live c dir table M μ r node g book planted nextBook inner z₁ finalRows desk₁
        (desk (Y.gather out))

set_option maxRecDepth 4096 in
theorem Bank.WindowWritten.pending {keep : BlockImage j → Prop}
    (delivered : Y.WindowWritten a p big live s t frame c f scope A keep) :
    Y.PendingRoot a p big live s t frame c f A keep := by
  obtain ⟨v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,k,y,inner,z,entry,moved,heap,away,
    safe,fleet,num,before,off,remote,names,evidence,route,hold,mid,node,M,μ,z₁,planted,next,rows,
    ptr,fresh,receipt,others,links,trees,kept,closed,done_⟩ := delivered
  obtain ⟨left,new_,right,chain,hull,_,change⟩ := done_.planted
  have eq : t.heap=rows ∪ (next ∪ inner) := done_.ready.heap
  have apart := done_.ready.dis
  have mod_ := Repointed.of_split before eq apart (done_.edit.same.trans change.keys)
  obtain ⟨i,hit,_⟩ := moved.contacts p (live_tickets a p live)
  obtain ⟨after,cut,contacts,stable⟩ := mod_.restore remote heap away (area entry) hit moved.contacts
  have moved_ := mod_.trim heap away cut.split
  obtain ⟨now,lookup⟩ := moved_.residents fleet
  have stable_ : ∀i∈c.area f,after.lookup i=s.heap.lookup i := by
    intro i hi
    have mem := fleet.joint.live hi
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp mem
    have base : (w ∪ (book ∪ inner)).lookup i=some row := by
      rw [←before,heap,Finmap.lookup_union_left mem,rd]
    have growth := Owner.Solo.union_grow route.kept route.apart _ _ base
    change after.lookup i=(desk (Y.gather s)).heap.lookup i
    rw [route.split,growth,lookup i hi,rd]
  have spare := ((outside_more route.kept H mate).trans kept).trans (outside_more done_.kept M μ)
  have protect := moved_.archive safe heap away before eq cut.split ⟨spare.spare⟩
  have nextLevel : Header.Level ((Y.gather t).reg 5) j := by
    change Header.Level ((desk (Y.gather t)).reg 5) j
    rw [show (desk (Y.gather t)).reg 5=mid.reg 5 from done_.pins.level,receipt.saved 5 (by decide)]
    exact level_of_layout route.ready
  have tracked := Y.track_gather entry stable nextLevel hold
  have pins := route.placed ptr receipt names done_.planted chain
  have finalPins : ∀x∈left++new_++right,∃row,next.lookup (g x.point)=some row ∧
      row 0=.ptr (table.addr (Slot.target a p live)) ∧ row 1=.ptr x.addr := by
    intro x hx
    obtain ⟨v,rd,slot,ptr⟩ := pins _ hx
    obtain ⟨u,found,same⟩ := done_.edit.keep _ _ rd
    exact ⟨u,found,(same 0 (by decide)).trans slot,(same 1 (by decide)).trans ptr⟩
  refine ⟨after,dir,M,μ,rows,next,inner,node,g,table.addr (Slot.target a p live),
    cut.split,cut.apart,stable_,done_.ready,closed,fun _ h =>
      (Owner.Solo.return_card receipt route.ready kept h).more done_.kept,⟨_,chain,hull,finalPins⟩,links,?_⟩
  have lay := Owner.Marker.restore_layout route ptr fresh receipt others kept closed done_ links
  have positions := Owner.Marker.restore_pins route ptr receipt others names done_.planted
  have update := Owner.Marker.relink (bench:=Y.gather t) moved.ranks rfl num lay before off route.separated
    eq apart done_.apart (Owner.Marker.pins_preserved positions done_.edit) change done_.edit
  obtain ⟨trim,separate⟩ := update.trim (Y.kept_view t after) cut
  have extra := protect.borrow trim.read trim.apart separate now.away
  have actual := done_.queued
  change ReadyQueue _ _ _ (t.reg (Y.route 19)) _ at actual
  rw [Y.private_ _ (by decide) (by decide) (by decide)] at actual
  have readable := actual.more (Buckets.PairPage.mask_keep rows (packedRows M μ))
  refine ⟨⟨now.joint,now.align,now.valid,now.distinct,v,addr,td,dir,table,ids,x,rows,M,μ,r,next,g,
      tracked,trim,separate,contacts,now.away,protect,trees,readable⟩,
    borrowed A (fixedRows M rows μ) r,r,?_,rfl,fun _ hi => Option.some.inj (protect.cut _ hi),
    ⟨now.joint,now.align,now.valid,now.distinct,v,addr,td,dir,table,ids,x,rows,M,μ,r,next,g,
      tracked,trim,separate,contacts,now.away,extra,trees,readable⟩,
    actual.more (Buckets.First.retain _ _)⟩
  intro i hi
  exact Finmap.mem_union.mpr (.inr hi)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
