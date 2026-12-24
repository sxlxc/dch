module

public import DCH.Hull.ChartEpochTicketRootTrack
public import DCH.Hull.ChartSlotGroveTableRestore
public import DCH.Hull.ChartSlotGrovePortalReturn
public import DCH.Hull.ChartSlotOwnerPinSoloBranch
public import DCH.Hull.ChartSlotGroveIndexCover
public import DCH.Hull.ChartSlotGroveIndexSoloClosure
import Mathlib.Tactic

/-! The full output has the original rank projection, all surviving locator rows and actual new owner pointers. The returned paths feed the journal executor while every other occupied slot retains its original tree. -/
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

theorem Bank.kept_view (Y : Bank W) (t : Memory K 6) (after : Rows 6) :
    Retained (Y.gather t) (Y.view ⟨t.extra,after⟩) := by
  have same := Y.save_retained t (Y.gather t) after
  unfold Bank.save Bank.gather at same
  rw [RegisterMap.store_gather] at same
  exact same

def Bank.Written (Y : Bank W) (a : State hs hp j) (p : Point) (big : 256≤j)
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
    ∃evidence : Prop,Owner.RoutedTree a p big live c dir table ids x w z H mate r g book inner (desk (Y.gather t)) evidence ∧
    (∀i,(∀l,Y.saved l≠i) → out.extra i=t.extra i) ∧
    ∃desk₁ node M μ z₁ nextBook finalRows,
      (desk (Y.gather t)).reg 1=.ptr node ∧
      node∉x.keys ∧
      Grove.Cleanup.Arrival x dir p H node (Owner.removedLines a p live)
        (desk (Y.gather t)) desk₁ M ∧
      Owner.Solo.Unmoved a p live dir table x H M ∧
      Owner.Solo.LinkedRoot M node ∧
      keep ⟨dir,table,ids,x,finalRows,M,μ,nextBook,g⟩ ∧
      Lift.Kept H z mate M z₁ μ ∧ Lift.Closed M ∧
      Owner.Solo.Enqueued a p big live c dir table M μ r node g book nextBook inner z₁ finalRows desk₁
        (desk (Y.gather out))

def Bank.PendingRoot (Y : Bank W) (a : State hs hp j) (p : Point) (big : 256≤j)
    (live : p∈a.data.live) (s t : Memory K 6) (frame : Rows 6) (c : Config) (f : Fleet)
    (A : ArchiveRows)
    (keep : BlockImage j → Prop := BlockImage.satisfies (Grove.Cover (a.erase p big live).ret)) :=
  ∃after d M μ z next inner node,∃g : Point → ℕ,∃slot,
    t.heap=after ∪ frame ∧ after.Disjoint frame ∧
    (∀i∈c.area f,after.lookup i=s.heap.lookup i) ∧
    Descent.Ready (desk (Y.gather t)) M μ z (next ∪ inner) ∧ Lift.Closed M ∧
    (∀q∈a.data.live,Paired c M z μ d q) ∧
    (∃X,Merger.Physical.SourceSplice.Thread M node X ∧
      JoinDelete.Physical.JoinVisibility.HullList d M ((Owner.removedLines a p live).erase p) X ∧
      ∀x∈X,∃row,next.lookup (g x.point)=some row ∧ row 0=.ptr slot ∧ row 1=.ptr x.addr) ∧
    Owner.Solo.LinkedRoot M node ∧
    Buffered Y (a.erase p big live).ret a.data.idx (emitErase a p big live).journal.ret ⟨t.extra,after⟩ c f A keep

set_option maxRecDepth 4096 in
theorem Bank.Written.pending {keep : BlockImage j → Prop}
    (delivered : Y.Written a p big live s t frame c f scope A keep) :
    Y.PendingRoot a p big live s t frame c f A keep := by
  obtain ⟨v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,k,y,inner,z,entry,moved,heap,away,
    safe,fleet,num,before,off,remote,names,evidence,route,hold,mid,node,M,μ,z₁,next,rows,
    ptr,fresh,receipt,others,links,trees,kept,closed,done_⟩ := delivered
  obtain ⟨left,new_,right,chain,hull,_,change⟩ := done_.planted
  have eq : t.heap=rows ∪ (next ∪ inner) := done_.ready.heap
  have apart := done_.ready.dis
  have mod_ := Repointed.of_split before eq apart change.keys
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
  have pins := Owner.Solo.placed_positions route ptr receipt names done_.planted chain
  refine ⟨after,dir,M,μ,rows,next,inner,node,g,table.addr (Slot.target a p live),
    cut.split,cut.apart,stable_,done_.ready,closed,fun _ h =>
      (Owner.Solo.return_card receipt route.ready kept h).more done_.kept,⟨_,chain,hull,pins⟩,links,?_⟩
  have lay := Owner.Solo.restore_layout route ptr fresh receipt others kept closed done_ links
  have positions := Owner.Solo.restore_pins route ptr receipt others names done_.planted
  have update := Owner.Solo.relink (x:=Y.gather t) moved.ranks rfl num lay before off route.separated
    eq apart done_.apart positions change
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

set_option maxRecDepth 4096 in
theorem Bank.EmittedRoot.pending
    (delivered : Y.EmittedRoot a p big live s t frame c f scope A n ys price) :
    Y.PendingRoot a p big live s t frame c f A := by
  obtain ⟨v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,k,y,inner,z,entry,moved,heap,away,
    safe,fleet,num,before,off,remote,names,route,hold,mid,node,cell,M,μ,z₁,next,rows,
    ptr,trail,receipt,restored,kept,closed,done_⟩ := delivered
  have trees : Grove.Cover (a.erase p big live).ret dir table x M := by
    obtain ⟨root,addr⟩ := Owner.Solo.original_node route.path.entered ptr
    exact receipt.cover route.keptImage (root.handle.trans (congrArg Word.ptr addr))
      (restored (Grove.Prepare.Operand.Index.terminalClosure hs x.keys dir p))
  have fresh : node∉x.keys := by
    generalize Owner.removedLines a p live=S at trail
    cases trail with
    | more layer _ => exact fun h => layer.not_owned h (layer.pair.header List.mem_cons_self)
  apply Bank.Written.pending (scope:=scope)
  exact ⟨v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,k,y,inner,z,entry,moved,heap,away,
    safe,fleet,num,before,off,remote,names,_,route,hold,mid,node,M,μ,z₁,next,rows,
    ptr,fresh,Grove.Cleanup.single receipt,Owner.Solo.Unmoved.single route.keptImage receipt,
    receipt.paths trail,trees,kept,closed,done_⟩

theorem Bank.EmittedRoot.buffer
    (delivered : Y.EmittedRoot a p big live s t frame c f scope A n ys price) :
    ∃after,t.heap=after ∪ frame ∧ after.Disjoint frame ∧
    (∀i∈c.area f,after.lookup i=s.heap.lookup i) ∧
      Buffered Y (a.erase p big live).ret a.data.idx (emitErase a p big live).journal.ret
        ⟨t.extra,after⟩ c f A (BlockImage.satisfies (Grove.Cover (a.erase p big live).ret)) := by
  obtain ⟨after,_,_,_,_,_,_,_,_,_,eq,away,same,_,_,_,_,_,finish⟩ := delivered.pending
  exact ⟨after,eq,away,same,finish⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
