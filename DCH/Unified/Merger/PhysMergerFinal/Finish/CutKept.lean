module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutFields
import Mathlib.Tactic

/-! The two renewals preserve the actual bridge heap at all external
addresses, and retain the immutable fields of every locator. -/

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
variable {enc : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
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
open BackPrep (FreshSites siteLinkHeap)
variable {sta change : List SiteData}
  {l r' : DisjointCoreBack.Segment}
  {west : low_.Input} {east : high_.Input} {lane : Fin 16 → Word}
open BackChain (Preparation Agrees)
open RenewPrep (laneTail)
variable {w : FreshSites l} {e' : FreshSites r'}
variable {plan : Plan} {win : Hull.Window} {qs : List GuardWindow.Queue.Ticket} {rs : List SearchResult}
  {finalHeap : Heap}


namespace Retiring
variable {m : TieBookWrapper.Mem} {z : Choice job d} {input : z.Input}
  {q : Preparation (cutHeadField d) d m}

theorem Choice.Fits.locate (ok : Fits input q) (actual : Built job)
    (edit : PerturbedEdit I K b p xs J G flip) (mv : v ∈ job.data.all) :
    v.addr ∉ (Replay.saved q).keys ∧ q.plan.hook.root ≠ v.addr ∧ q.plan.hook.pre ≠ some v.addr := by
  obtain ⟨sd,n⟩ := side_of_all mv
  have off := (locator_off (surviving_shadow actual edit d) n (List.Subset.refl _)).1
  rw [Replay.saved_keys,ok.retired,ok.plan.2.2.2.1]
  refine ⟨?_,?_,?_⟩
  · intro hit
    obtain ⟨c,mc,key⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hit)
    exact off (List.mem_flatMap.mpr ⟨_,z.inc mc,key⟩)
  · intro e
    obtain ⟨_,rd,_,bit,_⟩ := job.post.nodes _ _ n
    obtain ⟨_,lk,ptr,_⟩ := job.post.chains.2
    change root = v.addr at e
    rw [←e] at rd
    cases Option.some.inj (rd.symm.trans lk)
    rw [bit] at ptr
    cases t : DisjointCoreWindow.ArchivePath.archives job.data false <;>
      simp [t,front,TieBookWrapper.bit,optPtr] at ptr
  intro hit
  obtain ⟨c,mc,eq⟩ := List.mem_map.mp (List.mem_of_getLast? (show
    (z.left.map Cut.addr).getLast? = some v.addr from hit))
  exact off (List.mem_flatMap.mpr ⟨c,by simp [z.pieces,mc],by simp [Cut.ids,eq]⟩)

theorem Fields.mem {P : Fin 10 → Prop} (a : Fields h k i P) (live : i ∈ h) : i ∈ k := by
  obtain ⟨_,rd⟩ := Finmap.mem_iff.mp live
  obtain ⟨_,lk,_⟩ := a _ rd
  exact Finmap.mem_of_lookup_eq_some lk

end Retiring

namespace WiredBatch

theorem withCuts_keep (a : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (pair : Pair low_.blank high_.blank ⟨lane,wire.heap⟩)
    (w₀ : Fresh archive ps b false sta change wire w)
    (e₀ : Fresh archive ps b true sta change wire e')
    (done : WithCuts (proposal job events div jobs pair w e' win) qs rs finalHeap) :
    ∃ middle, Bridged (proposal job events div jobs pair w e' win) qs rs middle ∧
      (∀ i ∈ middle, i ∈ wire.heap → i ∉ limbs job false → i ∉ limbs job true →
        finalHeap.lookup i = middle.lookup i) ∧
      ∀ v ∈ job.data.all, v.addr ∈ finalHeap ∧
        Retiring.Fields middle finalHeap v.addr (fun j => j ≠ 1 ∧ j ≠ 7) := by
  obtain ⟨middle,_,bridge,cut,renew⟩ := done.rows
  obtain ⟨s,t,z,sep,away⟩ := a.duo actual edit w₀ e₀ pair bridge
  obtain ⟨u,left,right⟩ := z.results cut renew
  have l (i) (m : i ∈ wire.heap) : i ∉ s.keys := fun n => sep _ (Finmap.mem_keys.mp n) m
  have r (i) (m : i ∈ wire.heap) : i ∉ t.keys := fun n => away _ (Finmap.mem_keys.mp n)
    (Finmap.mem_keys.mp (prep_grows pair.l (Finmap.mem_keys.mpr m)))
  refine ⟨middle,bridge,?_,?_⟩
  · intro i live m x y
    have lo := Replay.keep_outer left live (fun n => (Finset.mem_union.mp n).elim
      (fun n => x (pair.left.writes_in (Finset.mem_union_left _ (Finset.mem_union_right _ n))))
      (l _ m)) (fun n => x (pair.left.slab_writes n))
    have mem : i ∈ u := by rw [Finmap.mem_iff,lo];exact Finmap.mem_iff.mp live
    exact (Replay.keep_outer right mem (fun n => (Finset.mem_union.mp n).elim
      (fun n => y (pair.right.writes_in (Finset.mem_union_left _ (Finset.mem_union_right _ n))))
      (r _ m)) (fun n => y (pair.right.slab_writes n))).trans lo
  intro v mv
  obtain ⟨d,n⟩ := side_of_all mv
  have key := limb_loc n List.mem_cons_self
  have wireLive := a.ext_in (Finmap.mem_keys.mp (bg.limbs_in d actual edit key))
  have full := Finmap.mem_keys.mp (prep_grows pair.r (prep_grows pair.l (Finmap.mem_keys.mpr wireLive)))
  have eq := a.protected_row actual edit pair w₀ e₀ bridge full (.inl ⟨_,key⟩)
  have mem : v.addr ∈ middle := by rw [Finmap.mem_iff,eq];exact Finmap.mem_iff.mp full
  obtain ⟨old,top,pre⟩ := pair.left.locate actual edit mv
  obtain ⟨old',top',pre'⟩ := pair.right.locate actual edit mv
  have first := Replay.keep_locator left mem (fun n =>
    (Finset.mem_union.mp n).elim old (l _ wireLive)) top pre
  have last := Replay.keep_locator right (first.mem mem) (fun n =>
    (Finset.mem_union.mp n).elim old' (r _ wireLive)) top' pre'
  exact ⟨last.mem (first.mem mem),first.trans last⟩

end WiredBatch
end DCH.Unified.Merger.PhysMergerFinal.Finish
