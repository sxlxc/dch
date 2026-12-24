module

public import DCH.Hull.ChartSlotArchiveSchedule
import DCH.Hull.ChartSlotGroveIndexScratch
import Mathlib.Tactic

/-! The live schedule pays for the actual joined roots. Determinism on the very same input recovers the tree of archived leaves without charging a second run. -/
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

set_option maxRecDepth 4096 in
theorem packed_execute (v : Tagged hs hp j) (p : Point) (big room fresh_) (s : Host 24)
    (start : Start s w frame H mate)
    (state : Blocks.State v db ids (slotBank (window s H) m) m) (old : Over m H)
    (ok : ArchivedForest v past d db m H) (new_ : Fresh v past p)
    (leaf : Rooted hs m.keys d H (s.reg 22) ((BlockState.primary hs).singleton p).ret)
    (roots : ∀r∈v.data.frame.epoch.head.ranks.flatten,
      Group.Native.Live d H (content m db r) (v.data.frame.epoch.head.blocks.get r)) :
    let f := v.data.frame.epoch.head
    let ins := (v.data.frame.add p big room fresh_).data.primary
    let dest := (v.add p big room fresh_).ret.data.frame.epoch.head
    let price := (Journal.emitAdd v p big room fresh_).primary
    let q := plan (degree j) f.ranks
    ∃t k K next r,∃g : Names,
      (compile Group.Native.execute).Runs s t (616*(j+1)+79380*price+140) (s.size+324*price) ∧
      Start t k frame K next ∧ Kept H w mate K k next ∧ Extends H K ∧ Over m K ∧ (∀i∈H.keys,g i=i) ∧
      t.reg 12=front (ids.drop q.levels) .nil ∧ q.retired++f.free=r::dest.free ∧
      dest.ranks=q.finish r ∧ PointsTo (directory g d) K (t.reg 4) (dest.blocks.get r) ∧
      Rooted hs m.keys (directory g d) K (t.reg 4) (journal v past p).result.final ∧
      Reports hs (directory g d) K .nil ins.births (t.reg 23) := by
  let price := (Journal.emitAdd v p big room fresh_).primary
  let f := v.data.frame.epoch.head
  let step := v.data.frame.add p big room fresh_
  let dest := (v.add p big room fresh_).ret.data.frame.epoch.head
  obtain ⟨stage,pay⟩ := tagged_stages v p big room fresh_ state
  have bound := Blocks.selection_cost v p big
  rw [Blocks.selection_eq] at bound

  obtain ⟨u,probe_,heap,at_,begin_,blank⟩ := search_runs (window s H) db.addr f.ranks state.ready.rank.header
    old state.ready.root state.ready.level big bound
  have present : Rooted hs m.keys d u.heap (u.reg 4) ((BlockState.primary hs).singleton p).ret := by
    rw [heap,begin_];exact leaf
  have more : Over m u.heap := by rw [heap];exact old
  have use_ : ∀r∈(plan (degree j) f.ranks).retired, Group.Native.Live d u.heap (content m db r) (f.blocks.get r) := by
    rw [heap]
    intro r hr
    apply roots
    change r∈f.ranks.flatten
    rw [plan_partition (degree j) f.ranks]
    exact List.mem_append_left _ (List.mem_append_left _ hr)
  obtain ⟨x,loop,ext,cursor,result,log⟩ := Delayed.cascade_runs hs u stage state.ready.rank.unique more at_ present.visible use_
  have arc : ∀r∈(plan (degree j) f.ranks).retired, StoredAt hs m.keys d u.heap (content m db r) ((image v past).get r) := by
    intro r hr
    have hit : r∈f.ranks.flatten := by
      rw [plan_partition (degree j) f.ranks]
      exact List.mem_append_left _ (List.mem_append_left _ hr)
    rw [heap,image_at hit]
    exact ok.2 _ hit
  obtain ⟨y,replay,_,_,children,_⟩ := Grove.cascade_runs hs u (schedule state big ok.1 new_)
    (balanced ok.1 p) state.ready.rank.unique more at_ present arc
  have same : y=x := JoinDelete.Physical.SlotSplice.Scratch.same replay loop
  subst y
  rw [heap] at ext
  rw [blank] at log
  obtain ⟨r,choice,pick,ranks,_⟩ := Slot.tagged_choice v p big room fresh_
  obtain ⟨_,head,_⟩ := add_origin hs v.data.frame.store (degree j) (rankBudget j) p step.data step.returned
  have eq : step.data.primary.head=dest := head.trans (congrArg Catalog.Store.head step.updated)
  have output := choice.payload
  dsimp only [step] at eq
  rw [eq] at output
  rw [←output] at result
  have cap := probe_.output_size
  have both : (defer Group.Native.execute).Runs (window s H) x (88*(j+1)+11340*price+20)
      ((window s H).size+162*price) := by
    rw [Group.Native.execute,defer_seq,defer_eq growing_search]
    exact (Routine.seq_runs 11 probe_ loop).mono (by omega) (by omega)
  obtain ⟨t,k,g,K,next,run,finish,growth,rec_⟩ := dispatch start both ext
  have fixed := rec_.held
  refine ⟨t,k,K,next,r,g,run.mono (by omega) (by omega),finish,rec_.retains,growth,old.more growth,
    fixed,?_,pick,ranks,?_,?_,?_⟩
  · change t.reg (reg 12)=_
    rw [rec_.heap.ports 12,row_apply,cursor.next]
    apply live_fixed _ fixed
    intro i hit
    have mem : i∈ids := List.mem_of_mem_drop (Arena.front_mem hit.symm)
    obtain ⟨_,rd⟩ := Finmap.mem_iff.mp (state.ready.rank.header.live i mem)
    obtain ⟨_,found,_⟩ := old.lookup rd
    exact Finmap.mem_of_lookup_eq_some found
  · change PointsTo _ _ (t.reg (reg 4)) _
    rw [rec_.heap.ports 4];exact points_to rec_.image result
  · change Rooted hs m.keys _ _ (t.reg (reg 4)) _
    rw [rec_.heap.ports 4];apply children.rename rec_.image
    intro i hi
    obtain ⟨_,rd⟩ := Finmap.mem_iff.mp hi
    obtain ⟨_,hit,_⟩ := old.lookup rd
    exact fixed _ (Finmap.mem_of_lookup_eq_some hit)
  · change Reports _ _ _ _ _ (t.reg (reg 23))
    rw [rec_.heap.ports 23];exact moved_reports rec_.image log

end Historical
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
