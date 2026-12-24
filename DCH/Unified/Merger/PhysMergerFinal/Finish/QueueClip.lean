module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.QueueField
import Mathlib.Tactic

/-! Transfer a clipped search to the prepared heap. A clipped endpoint can share a cache row because both cuts preserve all three point fields. -/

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

open MergerReplace.Search (model atAddr)
open Bridge (Located ask)

theorem located_nodes (where_ : Located x e τ) :
    (∀ i < e.query.A.length, ∃ v ∈ x.all, v.node = e.query.a i) ∧
    (∀ i < e.query.B.length, ∃ v ∈ x.all, v.node = e.query.b i) := by
  obtain ⟨d,l,r,u,v,pos,eq,_⟩ := where_
  obtain ⟨_,_,left⟩ := pos.left
  obtain ⟨_,_,right⟩ := pos.right
  rw [eq]
  constructor
  · intro i hi
    have bound : i < l.length := by simpa [ask,model] using hi
    exact ⟨l[i],inAll (left.sub.subset (List.getElem_mem bound)),by simp [ask,atAddr,bound]⟩
  intro i hi
  have bound : i < r.length := by simpa [ask,model] using hi
  exact ⟨r[i],inAll (right.sub.subset (List.getElem_mem bound)),by simp [ask,atAddr,bound]⟩

theorem QueueField.clipped {q : CrossingWire.Edges}
    (a : QueueField job events post finalHeap)
    (pub : Ticket.Published job div e q)
    (dis : div.Disjoint job.ext)
    (fields : CrossingWire.PreservesFields div post)
    (loc : Located job.data e τ)
    (clip : Clipped (div ∪ (job.ext ∪ f)) e) :
    Nonempty (Clipped (queuePhy finalHeap div job.ext) e) := by
  obtain ⟨_,_,east,r,known,_,row,sep,rd⟩ := pub
  have hl := clip.left
  have hr := clip.right
  rw [row] at hl hr
  have l : (Contact.firstNode east r).node = clip.z.l := Word.ptr.inj hl
  have r' : (Contact.lastNode east r).node = clip.z.r := Word.ptr.inj hr
  have ll := a.node_read dis (inAll (Ticket.first_mem known))
  have ml : Contact.lastNode east r ∈ job.data.all := by
    cases east
    · exact inAll known.second.2
    exact inAll known.first.2
  have rr := a.node_read dis ml
  rw [l] at ll
  rw [r'] at rr
  have live : clip.z.live (queuePhy finalHeap div job.ext) :=
    ⟨ll.1.trans clip.live.1,rr.1.trans clip.live.2⟩
  refine ⟨clip.z,live,clip.left,clip.right,clip.chains.ta,clip.chains.tb,
    ⟨clip.chains.left.toLayout,?_⟩,⟨clip.chains.right.toLayout,?_⟩,?_⟩
  · intro i hi
    obtain ⟨v,mv,eq⟩ := (located_nodes loc).1 i hi
    have same := (a.node_read dis mv).1
    rw [eq] at same
    exact (cut_same (F:=clip.z) same).trans (clip.chains.left.nodeRow i hi)
  · intro i hi
    obtain ⟨v,mv,eq⟩ := (located_nodes loc).2 i hi
    have same := (a.node_read dis mv).1
    rw [eq] at same
    exact (cut_same (F:=clip.z) same).trans (clip.chains.right.nodeRow i hi)
  obtain ⟨divrow,read,eq⟩ := fields _ _ rd
  have m := Finmap.mem_of_lookup_eq_some rd
  have lk := a.dividers_in _ _ read
  rw [sep,Contact.separator,SymSepRow,clip.z.free (fun e => ll.2 (e ▸ m)) (fun e => rr.2 (e ▸ m)),
    phy_at (Finmap.mem_union.mpr (.inl m))]
  exact ⟨divrow,lk,eq 0 (by decide) (by decide),eq 1 (by decide) (by decide),
    eq 2 (by decide) (by decide),eq 3 (by decide) (by decide),eq 4 (by decide) (by decide),
    a.point (inAll known.first.1) live,a.point (inAll known.first.2) live,
    a.point (inAll known.second.1) live,a.point (inAll known.second.2) live⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish
