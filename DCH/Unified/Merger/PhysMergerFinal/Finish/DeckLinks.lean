module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.LaneBlank
public import DCH.Unified.Merger.PhysMergerFinal.Finish.DeckRestore
import Mathlib.Tactic

/-! Replay an empty replacement on surviving shortcut cells and their two point copies. -/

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


namespace Retiring
open IndexedHull (prior afterWord words)
variable {l₀ r₀ : List ℕ}

theorem prior_delete (m : i ∈ l₀ ++ r₀) (nd : (l₀ ++ r₀).Nodup) (ds : List ℕ)
    (old : (l₀ ++ ds ++ r₀).Nodup) :
    (if r₀.head? = some i then optPtr l₀.getLast? else prior (l₀ ++ ds ++ r₀) i)
      = prior (l₀ ++ r₀) i := by
  rcases List.mem_append.mp m with h|h
  · have off : r₀.head? ≠ some i :=
      fun e => (List.nodup_append.mp nd).2.2 _ h _ (List.mem_of_head? e) rfl
    obtain ⟨u,v,rfl⟩ := List.append_of_mem h
    rw [ite_eq_right off,(words nd (l₀:=u) (n:=i) (r₀:=v++r₀) (by simp)).1,
      (words old (l₀:=u) (n:=i) (r₀:=v++ds++r₀) (by simp)).1]
  obtain ⟨u,v,rfl⟩ := List.append_of_mem h
  cases u with
  | nil => rw [ite_eq_left (by rfl)];exact (words nd (l₀:=l₀) (n:=i) (r₀:=v) rfl).1.symm
  | cons a u =>
    have off : (a :: u ++ i :: v).head? ≠ some i := by
      have dis := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
      exact fun e => dis (by simp [Option.some.inj e])
    rw [ite_eq_right off,
      (words nd (l₀:=l₀ ++ a::u) (n:=i) (r₀:=v) (by simp)).1,
      (words old (l₀:=l₀ ++ ds ++ a::u) (n:=i) (r₀:=v) (by simp)).1]
    simp only [List.getLast?_append]
    have some : (a :: u).getLast? ≠ none := by simp
    cases e : (a :: u).getLast? with
    | none => exact (some e).elim
    | some => rfl

theorem next_delete (m : i ∈ l₀ ++ r₀) (nd : (l₀ ++ r₀).Nodup) (ds : List ℕ)
    (old : (l₀ ++ ds ++ r₀).Nodup) :
    (if l₀.getLast? = some i then optPtr r₀.head? else afterWord (l₀ ++ ds ++ r₀) i)
      = afterWord (l₀ ++ r₀) i := by
  rcases List.mem_append.mp m with h|h
  · obtain ⟨u,v,rfl⟩ := List.append_of_mem h
    cases v with
    | nil =>
      rw [List.getLast?_concat,ite_eq_left rfl]
      exact (words nd (l₀:=u) (n:=i) (r₀:=r₀) (by simp)).2.symm
    | cons a v =>
      have off : (u ++ i :: a :: v).getLast? ≠ some i := by
        have dis := (List.nodup_cons.mp (List.nodup_append.mp
          (List.nodup_append.mp nd).1).2.1).1
        rw [List.getLast?_append]
        intro e
        apply dis
        apply List.mem_of_getLast?
        simpa using e
      rw [ite_eq_right off,(words nd (l₀:=u) (n:=i) (r₀:=a::(v ++ r₀)) (by simp)).2,
        (words old (l₀:=u) (n:=i) (r₀:=a::(v ++ ds ++ r₀)) (by simp)).2]
      rfl
  have off : l₀.getLast? ≠ some i := fun e =>
    (List.nodup_append.mp nd).2.2 _ (List.mem_of_getLast? e) _ h rfl
  obtain ⟨u,v,rfl⟩ := List.append_of_mem h
  rw [ite_eq_right off,(words nd (l₀:=l₀++u) (n:=i) (r₀:=v) (by simp)).2,
    (words old (l₀:=l₀++ds++u) (n:=i) (r₀:=v) (by simp)).2]

def CutShape (r : Row) (c : Cut) (ids : List ℕ) : Prop :=
  r 0 = .ptr c.left.cache ∧ r 1 = .ptr c.right.cache ∧
  r 2 = afterWord ids c.addr ∧ r 7 = prior ids c.addr

theorem Choice.shape (sel : Choice job d) (actual : Built job)
    (edit : PerturbedEdit I K b p xs J G flip) (mc : c ∈ sel.left ++ sel.right) :
    ∃ r, job.ext.lookup c.addr = some r ∧ CutShape (rewriteCut sel.entry c.addr r)
      c ((sel.left ++ sel.right).map Cut.addr) := by
  have survive : c ∈ surviving job d := by rw [sel.pieces];simp at mc ⊢;tauto
  obtain ⟨h,deck,_,fields⟩ := surviving_shadow actual edit d
  obtain ⟨l,u,eq⟩ := List.append_of_mem survive
  obtain ⟨row,rd,inv⟩ := fields _ survive _ (deck.read eq)
  have nd := (List.nodup_cons.mp deck.unique).2
  have links : CutShape row c ((surviving job d).map Cut.addr) := by
    have pos := words nd (l₀:=l.map Cut.addr) (r₀:=u.map Cut.addr) (n:=c.addr)
      (by simp [eq])
    rw [CutShape,pos.1,pos.2]
    exact ⟨inv _ (by unfold body;decide),inv _ (by unfold body;decide),
      inv _ (by unfold body;decide),inv _ (by unfold body;decide)⟩
  have mem := List.mem_map_of_mem (f:=Cut.addr) mc
  rw [List.map_append] at mem
  rw [sel.pieces,List.map_append,List.map_append] at nd links
  have unique : (sel.left.map Cut.addr ++ sel.right.map Cut.addr).Nodup :=
    nd.sublist (List.Sublist.append (List.sublist_append_left ..) (List.Sublist.refl _))
  refine ⟨row,rd,?_⟩
  rw [CutShape,List.map_append]
  obtain ⟨f₀,f₁,f₂,f₇⟩ := links
  simp +decide only [rewriteCut,f₀,f₁,f₂,f₇,entry,hook,and_false,and_true,ite_false]
  exact ⟨trivial,trivial,next_delete mem unique _ nd,prior_delete mem unique _ nd⟩

end Retiring
end DCH.Unified.Merger.PhysMergerFinal.Finish
