module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.TempSetup
import Mathlib.Tactic


@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

open CrossingWire (Item WireStore wireArgs wireCrossingsRoutine)
variable {wire : WireStore} {post boxes : Heap} {ps : List Item} {jobs : List Job}

open Retiring
variable {low_ : Choice job false} {high_ : Choice job true} {g : Heap}
  {u' : Store (16+16) 10}

open TieBookWrapper (Row)
variable {i : ℕ} {v : Loc} {d : Bool} {tab : IncidentTable}
  {x : Data} {cs : List Cut} {r : Row} {k : Heap} {idx : IncidentRec}

open GuardWindow
open LocalSearch (Clipped Fence)
open CrossingWire (restrictRows restrictRows_lookup QueueRows)
open SymbolicBridgeSearch (SymSepRow TaggedPointRow)
variable {finalHeap phy : Heap} {e : Event} {ys : List Event}

open TaggedLane
variable {words : Cost.Words} {patched : Heap} {jump : Bypasses}

theorem Temp.point (a : Temp job finalHeap words patched jump)
    (rows : QueueField job events post finalHeap) (m : v ∈ job.data.all) :
    TaggedPointRow (queuePhy patched div job.ext) v.cache v.point := by
  obtain ⟨d,md⟩ := Ticket.locate m
  obtain ⟨r,lk,fields,_⟩ := cache_fields job md
  obtain ⟨q,ptr,act⟩ := a.effect.read _ _ ((rows.cache _ m).trans lk)
  have hit := (phy_at (finalHeap:=patched) (Finmap.mem_union.mpr
    (.inr (Finmap.mem_of_lookup_eq_some lk)) : v.cache ∈ div ∪ job.ext)).trans ptr
  have eq (j : Fin 10) (small : j.val < 3) : q j = cacheRow v j := by
    refine ((act j).resolve_left ?_).2.trans (fields _ (by omega))
    rintro ⟨_,⟨c,_,_,_,rfl,_⟩,_⟩
    cases e : c.2 <;> simp +decide [e,PointerBridgeSearch.bypassField] at small
  exact ⟨q,hit,eq 0 (by decide),eq 1 (by decide),eq 2 (by decide)⟩

theorem Temp.divider {q : CrossingWire.Edges} (a : Temp job finalHeap words patched jump)
    (rows : QueueField job events post finalHeap)
    (pub : Ticket.Published job div e q) (fields : CrossingWire.PreservesFields div post)
    (off : Away job.data e.query.sep) :
    SymSepRow (queuePhy patched div job.ext) e.query.sep e.query.z := by
  obtain ⟨_,_,east,r,known,_,_,sep,rd⟩ := pub
  obtain ⟨divrow,read,eq⟩ := fields _ _ rd
  have m := Finmap.mem_of_lookup_eq_some rd
  have lk := (a.rest _ off).trans (rows.dividers_in _ _ read)
  rw [sep,Contact.separator,SymSepRow,phy_at (Finmap.mem_union.mpr (.inl m))]
  exact ⟨divrow,lk,eq 0 (by decide) (by decide),eq 1 (by decide) (by decide),
    eq 2 (by decide) (by decide),eq 3 (by decide) (by decide),eq 4 (by decide) (by decide),
    a.point rows (inAll known.first.1),a.point rows (inAll known.first.2),
    a.point rows (inAll known.second.1),a.point rows (inAll known.second.2)⟩

theorem Temp.tags_phy (a : Temp job finalHeap words patched jump) (d) :
    Tagged (queuePhy patched div job.ext) (job.data.lane d) (jump d) := by
  apply (a.tags d).move
  intro v mv
  obtain ⟨_,rd,_⟩ := node_info mv
  exact phy_at (Finmap.mem_union.mpr (.inr (Finmap.mem_of_lookup_eq_some rd)))

open Bridge (Solution Located retarget)
theorem Temp.solve (tmp : Temp job finalHeap words patched jump)
    (edit : PerturbedEdit I K b p xs J G flip)
    (all : ∀ᶠ τ in levels, ∃ first : First a target elapsed τ,
      Nonempty (Passage first s y events div initial final work))
    (search : Bridge.Searches job events div)
    (m : e ∈ emitted events)
    (sep : SymSepRow (queuePhy patched div job.ext) e.query.sep e.query.z) :
    ∃ q, Solution (queuePhy patched div job.ext) J.points e q ∧
      contacts (retarget e q) = contacts e ∧
      ∀ᶠ τ in levels, Located job.data (retarget e q) τ := by
  obtain ⟨v,mv,tail,rfl⟩ := Ticket.from_collect m
  obtain ⟨⟨base,ok⟩,_⟩ := before_clip search.stream mv
  obtain ⟨_,first,⟨st⟩⟩ := all.exists
  have mem : v.query.sep ∈ div := Finmap.mem_keys.mp
    (st.taken.shelf.keys.symm ▸ List.mem_toFinset.mpr (List.mem_map_of_mem mv))
  apply Bridge.solve_indexed (item:=Emit.relink v tail)
    (Bridge.backing st.taken.shelf.split mem) (tmp.tags_phy (div:=div))
    (fun τ => painted τ J G) ⟨base,Ticket.relink_valid ok tail⟩
  filter_upwards [all,job.ordered,tmp.safe,search.located,TieBookWrapper.padded edit.pivot.2.2.2 G]
    with τ at_ ord safe loc pad
  obtain ⟨first,⟨st⟩⟩ := at_
  obtain ⟨ctx,_⟩ := ord
  obtain ⟨d,l,r,cross⟩ := Bridge.witnessed ctx (Reverse.history first).repaired st.taken.shelf mv
  refine ⟨ctx.chains,pad.general.triples,safe,Ticket.relink_located (loc _ mv) _,
    d,l,r,⟨cross.pos.left,cross.pos.right⟩,sep,cross.active,?_,cross.denominator,cross.inside,
    cross.west,cross.east⟩
  intro F a b
  obtain ⟨_,_,s,u,h,l,r,i,j⟩ := cross.shape F a b
  exact ⟨a,b,s,u,h,l,r,i,j⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish
