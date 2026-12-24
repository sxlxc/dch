module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexCutKeys
import Mathlib.Tactic

/-! Account for both scratch banks and the cells released by each retirement. -/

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
  {job : Start.Work root I J K G u b flip p xs h f src out} {bg : Basis job}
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

open ArchivePath (Walk)
open BackPrep (FreshSites siteLinkHeap)
open CrossingWire (sideSites)
variable {first : First a target elapsed τ} {sta change : List SiteData}
  {l r' : DisjointCoreBack.Segment}
  {west : low_.Input} {east : high_.Input} {lane : Fin 16 → Word}

open BackChain (Preparation)
open RenewPrep (laneTail)
variable {w : FreshSites l} {e' : FreshSites r'}

variable {plan : Plan} {win : Hull.Window} {qs : List GuardWindow.Queue.Ticket} {rs : List SearchResult}

variable {beforeHeap : Heap} {ls rt : Tip.Register} {c : Cut} {z : Choice job d}
  {pair : Pair low_.blank high_.blank ⟨lane,wire.heap⟩}


open Indexing


private theorem agree_owners {js : List Job} {ls rs : List ℕ}
    (one : List.Forall₂ (fun z i => z.Written h i) js ls)
    (two : List.Forall₂ (fun z i => z.Written g i) js rs)
    (same : ∀ z ∈ js, ∀ i, z.Written h i → h.lookup z.site.addr = g.lookup z.site.addr) : ls = rs := by
  induction one generalizing rs with
  | nil => cases two;rfl
  | @cons z i js ls w _ ih =>
    cases two with
    | @cons _ j _ _ v rem =>
      have eq := w.2.symm.trans ((same z List.mem_cons_self i w).trans v.2)
      have heads : Word.ptr i = .ptr j := congrFun (Option.some.inj eq) 5
      exact congrArg₂ List.cons (Word.ptr.inj heads) (ih rem (fun u m => same _ (.tail _ m)))

namespace WiredBatch
variable (batch : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
  (actual : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)
  (w₀ : Fresh archive ps b false sta change wire w)
  (e₀ : Fresh archive ps b true sta change wire e')
  (run : WithCuts (proposal job events div jobs pair w e' win) qs rs finalHeap)
include batch actual edit w₀ e₀ run




theorem allocation_keys {left right : Word} (clean : CutUndo.Cleaned job left right finalHeap k)
    {ids : List ℕ} (alloc : Allocated job (proposal job events div jobs pair w e' win)
      k archive boxes ids bg) :
    k.keys = (ids.toFinset ∪ (wire.heap.keys \ ((emitted events).map Event.slot).toFinset)) \
      ((low_.cs ++ high_.cs).flatMap Cut.ids).toFinset := by
  obtain ⟨middle,_,bridge,cut,renew⟩ := run.rows
  obtain ⟨s,t,z,sep,away⟩ := batch.duo actual edit w₀ e₀ pair bridge
  obtain ⟨u,left,right⟩ := z.results cut renew
  have l (i) (m : i ∈ wire.heap) : i ∉ s.keys := fun n => sep _ (Finmap.mem_keys.mp n) m
  have r (i) (m : i ∈ wire.heap) : i ∉ t.keys := fun n => away _ (Finmap.mem_keys.mp n)
    (Finmap.mem_keys.mp (prep_grows pair.l (Finmap.mem_keys.mpr m)))
  have keep : ∀ i ∈ middle, i ∈ wire.heap → i ∉ limbs job false → i ∉ limbs job true →
      finalHeap.lookup i = middle.lookup i := by
    intro i live m x y
    have lo := Replay.keep_outer left live (fun n => (Finset.mem_union.mp n).elim
      (fun n => x (pair.left.writes_in (Finset.mem_union_left _ (Finset.mem_union_right _ n))))
      (l _ m)) (fun n => x (pair.left.slab_writes n))
    have mem : i ∈ u := by rw [Finmap.mem_iff,lo];exact Finmap.mem_iff.mp live
    exact (Replay.keep_outer right mem (fun n => (Finset.mem_union.mp n).elim
      (fun n => y (pair.right.writes_in (Finset.mem_union_left _ (Finset.mem_union_right _ n))))
      (r _ m)) (fun n => y (pair.right.slab_writes n))).trans lo
  obtain ⟨tmp,is_,drain,_,_,tab,table,ins⟩ := bridge.rows
  have loc := batch.located actual edit pair w₀ e₀ drain table
  have idsEq : is_ = ids := by
    apply agree_owners ins.rows alloc.writes
    intro z mz i wr
    have mh : z.site.addr ∈ sites (proposal job events div jobs pair w e' win).jobs :=
      List.mem_map_of_mem mz
    rw [show (proposal job events div jobs pair w e' win).jobs =
      reheader (siteLinkHeap w e' pair.r.output.heap) jobs from rfl,reheader_sites] at mh
    have mb : z.site.addr ∈ archive ∨ z.site.addr ∈ boxes := .inr (batch.header_idx mh)
    have off := batch.off (aux_in mb)
    have safe (d) : z.site.addr ∉ limbs job d :=
      fun m => off (Finmap.mem_keys.mp (bg.limbs_in d actual edit m))
    rw [clean.external_basis actual edit off]
    exact (keep _ (Finmap.mem_of_lookup_eq_some wr.2) (batch.aux mb).1 (safe false) (safe true)).symm
  subst is_

  have lhs := Replay.prep_keys (d:=false) (a:=pair.l) z.west sep
  have rhs := Replay.prep_keys (d:=true) (a:=pair.r) z.east away
  change pair.l.output.heap.keys = wire.heap.keys ∪ s.keys at lhs
  change pair.r.output.heap.keys = pair.l.output.heap.keys ∪ t.keys at rhs
  rw [lhs] at rhs
  have eq := drain.domain
  change tmp.keys = (siteLinkHeap w e' pair.r.output.heap).keys \ ((emitted events).map Event.slot).toFinset at eq
  rw [BackPrep.siteLinkHeap_keys,rhs] at eq
  have events_in : ((emitted events).map Event.slot).toFinset ⊆ wire.heap.keys := by
    rw [batch.partition.eq,activeRows,←CrossingWire.eventHeap_keys]
    simp only [Finmap.keys_union]
    intro i hi
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_union_left _ hi)))
  rw [show k.keys = finalHeap.keys from clean.keys,Replay.blank_result pair.right right,
    Replay.frame_keys,Replay.blank_result pair.left left,Replay.frame_keys,ins.keys,eq,
    Replay.saved_keys,Replay.saved_keys,pair.left.retired,pair.right.retired,
    List.flatMap_append,List.toFinset_append]
  ext i
  have s_off : i ∈ wire.heap.keys → i ∉ s.keys := fun m => l _ (Finmap.mem_keys.mp m)
  have t_off : i ∈ wire.heap.keys → i ∉ t.keys := fun m => r _ (Finmap.mem_keys.mp m)
  have fresh : i ∈ ids.toFinset → i ∉ tmp.keys :=
    fun m n => ins.fresh i (List.mem_toFinset.mp m) (Finmap.mem_keys.mp n)
  rw [eq] at fresh
  have in0 : i ∈ ((emitted events).map Event.slot).toFinset → i ∈ wire.heap.keys := @events_in i
  simp only [Finset.mem_sdiff,Finset.mem_union] at fresh ⊢
  constructor
  · rintro ⟨⟨own,lo⟩,hi⟩
    refine ⟨?_,fun n => n.elim (fun m => lo (.inl m)) (fun m => hi (.inl m))⟩
    rcases own with ptr|⟨(m|m)|m,ev⟩
    · exact .inl ptr
    · exact .inr ⟨m,ev⟩
    · exact (lo (.inr m)).elim
    exact (hi (.inr m)).elim
  rintro ⟨own,safe⟩
  have off : i ∉ s.keys ∧ i ∉ t.keys := by
    by_cases n : i ∈ wire.heap.keys
    · exact ⟨s_off n,t_off n⟩
    have miss := mt in0 n
    have ptr := own.resolve_right fun h => n h.1
    exact ⟨fun m => fresh ptr ⟨.inl (.inr m),miss⟩,fun m => fresh ptr ⟨.inr m,miss⟩⟩
  exact ⟨⟨own.imp_right fun m => ⟨.inl (.inl m.1),m.2⟩,
    fun n => n.elim (fun m => safe (.inl m)) off.1⟩,
    fun n => n.elim (fun m => safe (.inr m)) off.2⟩

end WiredBatch

end DCH.Unified.Merger.PhysMergerFinal.Finish
