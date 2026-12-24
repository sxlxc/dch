module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.StageBridge
import Mathlib.Tactic

/-! Complete the local spine frame on the heap with hull edges sewn.
The transfer proof need only account for the incoming contacts,
exterior links, and freshly threaded segment. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical

variable {P : Invariant} {d : Directory} {root : ℕ} {I J : Inputs} {K G : Finset Point}
  {side flip : Bool} {q : Point} {L : List Point} {u u' : Name} {p : Plan}
  {k front phase : ℕ} {h f : Heap} {w : SpineBack.Window} {s out : Start.Memory}
  {job : Start.Work root I J K G u side flip q L h f s out}

open SpineCore.Init
set_option maxRecDepth 4096

variable {x : Data} {base placed core z detached threadedHeap frame : Heap}
  {tab : IncidentTable}

theorem incoming_of_transfer
    (a : Transfer side job.x x tab w I J K G h detached threadedHeap frame (w.clean z))
    (ports : Ports frame (w.clean z) w.ids)
    {bank : ArchivePath.State}
    (hand : Handoff w bank root detached threadedHeap)
    (graph : Graph x root base)
    (placement : Placement base placed x.all.toFinset tab)
    (mask : Mask placed (w.clean z) (schedule x))
    (routes : w.routes z) : Incoming x tab w J G root placed z := by
  have top : root ∉ Extract.area x := by
    intro n
    apply (List.nodup_cons.mp graph.unique).1
    have mem := inside n
    simp only [internals,List.mem_append] at mem
    simp only [List.mem_append]
    tauto
  refine ⟨routes,⟨a.order,a.lanes,a.paths,a.owners,a.ends,a.caches,a.support,?_⟩,mask,
    (unmasked mask top).trans (Placement.header graph (fun _ m => List.mem_toFinset.mp m) placement),
    (a.outer.through ports ?_).move hand.exterior,(a.inner.through ports ?_).move hand.newSpine⟩
  · filter_upwards [job.post.links,a.contacts] with t past cover
    obtain ⟨col,geom,_⟩ := past
    exact recoverPins geom (cover col geom)
  all_goals
    intro i m
    simp only [Window.ids,List.mem_append] at m ⊢
    tauto

/-- An in-place archive update may have changed every field except the
two neighboring links. Recover the necessary port facts from the chains
themselves, without a global promise over all joins. -/
theorem incoming_of_links
    (a : Transfer side job.x x tab w I J K G h job.ext p.frame p.frame (w.clean z))
    (left : w.left = job.l) (right : w.right = job.right)
    (outer : Extract.line (w.clean z) (w.left ++ w.right))
    (inner : Extract.line (w.clean z) w.fresh)
    (graph : Graph x root base)
    (placement : Placement base placed x.all.toFinset tab)
    (mask : Mask placed (w.clean z) (schedule x))
    (routes : w.routes z) : Incoming x tab w J G root placed z := by
  have hand : Handoff w (saved job) root job.ext (w.clean z) := by
    have bank := job.post.saved
    exact ⟨bank.rootPtr,by rw [left]; exact bank.before,by rw [right]; exact bank.after,
      by rw [left,right]; exact job.post.spine,inner⟩
  have moved : Transfer side job.x x tab w I J K G h job.ext (w.clean z) (w.clean z) (w.clean z) :=
    ⟨a.order,a.lanes,a.paths,a.owners,a.ends,a.caches,a.support,
      line_ports hand.exterior outer,line_ports inner inner,a.contacts⟩
  exact incoming_of_transfer moved (fun _ _ _ lk => ⟨_,lk,rfl,rfl⟩)
    hand graph placement mask routes

theorem CheckedRows.full
    (cursor : CheckedWindow d job u' p w)
    (checks : ∀ x base, Repair d I J K G q u u' p x base → Tests job.x x I J K G)
    (mask : ∀ y base core tab, Repair d I J K G q u u' p y base →
      Transfer side job.x y tab w I J K G h job.ext p.frame p.frame (w.clean core) →
      (∀ᶠ τ in levels, DisjointCoreBack.Renewal p job.x y (painted τ I K) (painted τ J G) τ) →
      MaskData job y (fun _ => False)) :
    CheckedRows Finish.full d job u' p w :=
  fun y base core tab rep join renew =>
    ⟨mask y base core tab rep join renew,checks _ _ rep,fresh_of_repair rep,
      cursor y base core tab rep join renew⟩


end DCH.Unified.Merger.PhysMergerFinal.Finish
