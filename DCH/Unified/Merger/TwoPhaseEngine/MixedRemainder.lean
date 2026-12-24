module
public import DCH.Unified.Merger.TwoPhaseEngine.MixedInputs
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Mixed.Sweep
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands CertRefine ColumnRay PerturbCmp Overlay Fusion Refine Refine.Stationary
open TieBookWrapper (Heap Split)
open GuardWindowBridge Schedule DisjointCoreBack
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {d : Bool}
  {s t : State} {x : Data} {h base : Heap} {items : List (Item S T H)}
  {prior fresh : List Event} {batch : List ℕ} {done : List SiteData}

def added (fresh : List Event) (batch : List ℕ) (done : List SiteData) :=
  fresh.map Event.slot ++ (batch ++ done.flatMap SiteData.ids) ++ dividers fresh

theorem remainder {rest phy : Heap} {tail : List SiteData}
    (priorLog : Contact.Log base prior) (lg : Contact.Log t.heap (fresh ++ prior))
    (sp : Split t.heap (Emit.eventHeap fresh) rest)
    (rows : Region rest phy (batch ++ done.flatMap SiteData.ids))
    (ext : Region phy base (dividers fresh ++ tail.flatMap SiteData.ids))
    (ptr : ∀ e ∈ fresh, e.row 2 = .ptr e.query.sep) :
    ∃ frame, Region t.heap frame (tail.flatMap SiteData.ids) ∧
      Region frame base (added fresh batch done) ∧ Contact.Log frame (fresh ++ prior) := by
  have nd := lg.unique
  rw [List.map_append] at nd
  have slots := Region.of_split sp (Emit.event_keys fresh) (List.nodup_append.mp nd).1
  have all := (slots.compose rows).compose ext
  rw [←List.append_assoc] at all
  obtain ⟨frame,live,grow⟩ := all.move.partition
  have old := priorLog.mono grow.keep
  refine ⟨frame,live,grow,lg.unique,?_,?_,lg.links⟩
  · intro e m
    rcases List.mem_append.mp m with n|n
    · have key : e.slot ∈ frame := (grow.domain _).mpr (.inl
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem n))))
      exact (projected live _ key).trans (lg.live _ m)
    exact old.live _ n
  intro e m
  rcases List.mem_append.mp m with n|n
  · exact ⟨_,ptr _ n,(grow.domain _).mpr (.inl (List.mem_append_right _ (List.mem_map_of_mem n)))⟩
  exact old.dividers _ n

variable {item : Item S T H}
theorem Input.tail (pre : Input x d τ h base s (item::items) prior)
    {frame : Heap} {events : List Event}
    (reg : Region t.heap frame ((sites items).flatMap SiteData.ids))
    (sub : Seed.Contains base frame) (log : Contact.Log frame events)
    (rows : Worklist t.heap (sites items)) (pos : t.reg (port 0) = front ((sites items).map SiteData.addr))
    (nil : saved t (arg 9) = .nil) (hd : saved t (Emit.source 3) = headE events)
    (keep : ∀ i ∈ (sites items).flatMap SiteData.ids, t.heap.lookup i = s.heap.lookup i) :
    Input x d τ h frame t items events :=
  ⟨reg,rows,pos,nil,log,hd,fun _ _ lk => sub _ _ (pre.inc _ _ lk),
    ready_move (fun _ m => pre.ready _ (.tail _ m)) keep⟩

end DCH.Unified.Merger.TwoPhaseEngine.Mixed.Sweep
