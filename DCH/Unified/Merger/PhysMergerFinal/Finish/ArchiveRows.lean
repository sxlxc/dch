module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PrepRows
import Mathlib.Tactic

/-! Populate both sides of the archive port table on the prepared heap. Joining the first pair of lists does not disturb the second. -/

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

theorem WiredBatch.crossing (a : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
    (m : i ∈ (sideSites ps d).map SiteData.addr) : i ∈ boxes := by
  rw [CrossingWire.sideSites_ids] at m
  exact (a.after_.inventory.siteRows d).read m

theorem WiredBatch.outside (a : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
    (m : i ∈ archive) : i ∉ boxes :=
  fun n => a.after_.inventory.split.sep _ n (Finmap.mem_union.mpr (.inr
    (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl m))))))

theorem aux_in (m : i ∈ archive ∨ i ∈ boxes) :
    i ∈ activeRows boxes post archive events := by
  rcases m with yes|yes
  · exact Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr yes)))))
  exact Finmap.mem_union.mpr (.inl yes)

theorem link_same {s : FreshSites l}
    (no : i ∉ s.plain) (none_ : i ∉ s.crossing) : (s.link h).lookup i = h.lookup i := by
  rw [FreshSites.link,BackPrep.linkHeap]
  split
  · rfl
  rw [updField_lookup_ne _ _ (fun e => none_ (List.mem_of_head? e)),
    updField_lookup_ne _ _ (fun e => no (List.mem_of_getLast? e))]

theorem link_fields {s : FreshSites l} (no : i ∉ s.plain) :
    Fields h (s.link h) i (fun j => j ≠ 0) := by
  rw [FreshSites.link,BackPrep.linkHeap]
  split
  · exact .of_eq rfl
  intro r lk
  have keep : (updField h s.plain.getLast? 1 (front s.crossing)).lookup i = some r :=
    (updField_lookup_ne _ _ (fun e => no (List.mem_of_getLast? e))).trans lk
  obtain ⟨q,rd,same⟩ := SpineFront.read_update keep s.crossing.head? 0 (optPtr s.plain.getLast?)
  exact ⟨_,rd,fun j ne => by simp [same,ne]⟩

theorem WiredBatch.kept (a : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
    (w₀ : Fresh archive ps b false sta change wire w)
    (e₀ : Fresh archive ps b true sta change wire e')
    (notA : i ∉ archive) (notB : i ∉ boxes) :
    (siteLinkHeap w e' k).lookup i = k.lookup i := by
  have nw : i ∉ w.crossing := by rw [w₀.crossing];exact fun m => notB (a.crossing m)
  have ne : i ∉ e'.crossing := by rw [e₀.crossing];exact fun m => notB (a.crossing m)
  exact (link_same (h:=w.link k) (fun m => notA (e₀.live _ m)) ne).trans
    (link_same (fun m => notA (w₀.live _ m)) nw)

theorem WiredBatch.fresh_ready (a : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (pair : Pair west east ⟨lane,wire.heap⟩)
    (w₀ : Fresh archive ps b false sta change wire w)
    (e₀ : Fresh archive ps b true sta change wire e')
    (dis : List.Disjoint w.plain e'.plain) :
    w.Ready pair.r.output.heap ∧ e'.Ready (w.link pair.r.output.heap) := by
  have move {is : List ℕ} (walk : Walk wire.heap 1 is)
      (sub : ∀ i ∈ is, i ∈ archive ∨ i ∈ boxes) : Walk pair.r.output.heap 1 is :=
    walk.move fun i m _ rd => ⟨_,(a.rows actual edit pair (aux_in (sub i m))).trans rd,rfl⟩
  have next {is : List ℕ} (walk : Walk wire.heap 1 is)
      (sub : ∀ i ∈ is, i ∈ archive ∨ i ∈ boxes) (other : List.Disjoint w.plain is) :
      Walk (w.link pair.r.output.heap) 1 is := by
    apply (move walk sub).move
    intro i m q lk
    obtain ⟨_,rd,eq⟩ := link_fields (s:=w) (fun n => other n m) _ lk
    exact ⟨_,rd,eq 1 (by decide)⟩
  refine ⟨⟨move w₀.ready.plain (fun _ m => .inl (w₀.live _ m)),move w₀.ready.crossing ?_⟩,
    next e₀.ready.plain (fun _ m => .inl (e₀.live _ m)) dis,next e₀.ready.crossing ?_ ?_⟩
  · rw [w₀.crossing];exact fun _ m => .inr (a.crossing m)
  · rw [e₀.crossing];exact fun _ m => .inr (a.crossing m)
  rw [e₀.crossing]
  exact fun {_} m n => a.outside (w₀.live _ m) (a.crossing n)

end DCH.Unified.Merger.PhysMergerFinal.Finish
