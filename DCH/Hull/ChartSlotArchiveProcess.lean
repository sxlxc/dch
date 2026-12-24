module

public import DCH.Hull.ChartSlotArchiveExecute
public import DCH.Hull.ChartSlotPackedEnqueue
public import DCH.Hull.ChartSlotArchiveAdvance
import Mathlib.Tactic

/-! Preserve the physical archived source trees during publication, keeping live reports on the same roots. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open Lift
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


namespace Historical
variable {past : Archived rep j} {v : Tagged hs hp j} {p : Point}

private theorem publish_kept (v : Tagged hs hp j) (p : Point) (big room fresh_) (s : Host 24)
    (start : Start s m frame H mate)
    (leaf : PointsTo d H (s.reg 22) ((BlockState.primary hs).singleton p).ret)
    (log : Reports hs d H .nil (v.data.frame.add p big room fresh_).data.primary.births (s.reg 23)) :
    let price := (Journal.emitAdd v p big room fresh_).primary
    let es := (v.data.frame.add p big room fresh_).data.primary.births
    ∃t k K next,∃g : Names,packPublications.Runs s t (448*price+203) (s.size+4*price+2) ∧
      Start t k frame K next ∧ Kept H m mate K k next ∧ Extends H K ∧ (∀i∈H.keys,g i=i) ∧
      t.reg 4=s.reg 4 ∧ t.reg 22=s.reg 22 ∧
      Group.Native.Commands (directory g d) K (t.reg 6) (added p es) := by
  obtain ⟨u,run,ext,root,saved,out⟩ := enqueueAll_runs v p big room fresh_ (window s H) leaf log
  rw [←defer_eq growing_enqueueAll] at run
  obtain ⟨t,k,g,K,next,exec,ready,growth,receipt⟩ := dispatch start run ext
  have held := receipt.held
  refine ⟨t,k,K,next,g,exec.mono (by omega) (by omega),ready,receipt.retains,growth,held,?_,?_,?_⟩
  · change t.reg (reg 4)=_
    rw [receipt.heap.ports 4,row_apply,root]
    exact live_fixed (start.ready.2 4) held
  · change t.reg (reg 22)=_
    rw [receipt.heap.ports 22,row_apply,saved]
    exact live_fixed (start.ready.2 22) held
  · change Group.Native.Commands _ _ (t.reg (reg 6)) _
    rw [receipt.heap.ports 6];exact moved_commands receipt.image out

theorem process_runs (v : Tagged hs hp j) (p : Point) (big room fresh_) (s : Host 24)
    (x : Extra) (start : Start s w frame H mate)
    (state : Blocks.State v db ids (slotBank (window s H) m) m) (old : Over m H)
    (prior : ArchivedForest v past d db m H) (new_ : Fresh v past p)
    (leaf : Rooted hs m.keys d H (s.reg 22) ((BlockState.primary hs).singleton p).ret)
    (roots : ∀r∈v.data.frame.epoch.head.ranks.flatten,
      Group.Native.Live d H (content m db r) (v.data.frame.epoch.head.blocks.get r)) :
    let f := v.data.frame.epoch.head
    let ins := (v.data.frame.add p big room fresh_).data.primary
    let dest := (v.add p big room fresh_).ret.data.frame.epoch.head
    let price := (Journal.emitAdd v p big room fresh_).primary
    let q := plan (degree j) f.ranks
    ∃t k K next r d',
      process.Runs (s.extend x) (t.extend (Lift.saved s))
        (616*(j+1)+79828*price+379) (s.size+328*price+2) ∧
      Start t k frame K next ∧ Kept H w mate K k next ∧ Extends H K ∧ Over m K ∧
      Blocks.State v db ids (slotBank (window t K) m) m ∧
      q.retired++f.free=r::dest.free ∧ dest.ranks=q.finish r ∧
      PointsTo d' K (t.reg 16) (dest.blocks.get r) ∧
      Rooted hs m.keys d' K (t.reg 16) (promoted v past p) ∧
      Group.Native.Commands d' K (t.reg 19) (added p ins.births) ∧
      ArchivedForest v past d' db m K ∧
      (∀r∈f.ranks.flatten,Group.Native.Live d' K (content m db r) (f.blocks.get r)) ∧
      (∀a,d.base a∈H.keys → d'.base a=d.base a) := by
  obtain ⟨u,y,J,uMate,r,g,go,mid_,orig,ext,_,held,_,pick,ranks,out,forest,trace⟩ :=
    Historical.packed_execute v p big room fresh_ s start state old prior new_ leaf roots
  let a := u.put 22 (s.reg 22)
  have ready : Start a y frame J uMate := mid_.put 22 (live_more ext (start.ready.2 22))
  have head_ : PointsTo (directory g d) J (a.reg 22) ((BlockState.primary hs).singleton p).ret :=
    points_more leaf.visible ext held
  obtain ⟨t,k,K,next,f,put_,finish,second,ext',fixed,keep,_,queue⟩ :=
    publish_kept v p big room fresh_ a ready head_ trace
  let dir := directory f (directory g d)
  have push := packPublications.bank_runs (Lift.saved s) put_
  have run := Routine.seq_runs 0 (stash_runs s x)
    (Routine.seq_runs 0 ((compile Group.Native.execute).bank_runs (Lift.saved s) go)
      (Routine.seq_runs 0 (recover_leaf_runs s u)
        (Routine.seq_runs 0 push (recover_rank_runs s t))))
  have growth := ext.trans ext'
  refine ⟨wired s t,k,K,next,r,dir,run.mono (by omega) ?_,
    wired_start s t start.ready finish growth,orig.trans second,growth,old.more growth,wired_state s t K state,
    pick,ranks,?_,?_,queue,⟨prior.1,?_⟩,?_,?_⟩
  · have one := go.output_size
    have two := put_.output_size
    change t.size≤u.size+_+_ at two
    have same : a.size=u.size := rfl
    omega
  · change PointsTo _ _ (t.reg 4) _
    rw [keep];exact points_more out ext' fixed
  · change Rooted hs m.keys _ _ (t.reg 4) _
    rw [keep];exact forest.fixed ext' fixed
  · intro u hit
    exact (Rooted.fixed (prior.2 u hit) ext held).fixed ext' fixed
  · intro u hit
    exact points_more (points_more (roots u hit) ext held) ext' fixed
  · intro a ha
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (show d.base a∈H from ha)
    change f (g (d.base a))=_
    rw [held _ ha];exact fixed _ (Finmap.mem_of_lookup_eq_some (ext _ _ rd))


end Historical
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
