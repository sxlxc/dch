module

public import DCH.Unified.Merger.TaggedBridgeSearch.Storage
public import DCH.Unified.Merger.GuardWindow.Ticket
public import DCH.Unified.Merger.GuardWindowBridge.Lanes
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TaggedBridgeSearch
open Filter DCH DCH.PointerMachine DCH.Merger SymbolicBridgeSearch PointerBridgeSearch
open HeapFrame DCH.Unified.JoinDelete
open scoped Classical

open GuardWindowBridge GuardWindow.Queue
open DCH.JoinDelete.Physical (Directory)
open MergerReplace.Search (atAddr)

variable {R : ℕ} {s : Store R 10} {a locAddr : ℕ → ℕ} {tag : ℕ → Word}
  {A : SymChain} {i : ℕ} {src : Fin R}

/-- The caller has the contact pointer in a register. No locator scan is needed. -/
def resolveContactRoutine (src dst : Fin R) : Routine R 10 := rRead src 7 dst

theorem resolveContactRoutine_read (hc : PtrChainTagged s.heap a tag A) (hi : i < A.length)
    (ptr : s.reg src = .ptr (a i)) (dst : Fin R) :
    (resolveContactRoutine src dst).Runs s (s.put dst (tag i)) 1 s.size := by
  have run := rRead_runs s src 7 dst ptr (hc.nodeRow i hi)
  rw [taggedRow,Function.update_self] at run
  exact run

theorem resolveContactRoutine_runs
    (hc : PtrChainTagged s.heap a (fun k => .ptr (locAddr k)) A) (hi : i < A.length)
    (ptr : s.reg src = .ptr (a i)) (dst : Fin R) :
    ∃ t, (resolveContactRoutine src dst).Runs s t 1 s.size ∧ t.heap = s.heap ∧
      t.reg dst = .ptr (locAddr i) ∧ ∀ r, r ≠ dst → t.reg r = s.reg r :=
  ⟨_,resolveContactRoutine_read hc hi ptr dst,rfl,Function.update_self ..,
    fun _ ne => Function.update_of_ne ne ..⟩

/-- Both fields of the queue's contact record use the final search indices. -/
theorem resolveContactRoutine_queue (x : Ticket) (r : SearchResult) (side : Bool)
    (hc : PtrChainTagged s.heap (if side then x.query.b else x.query.a) tag A)
    (hi : (if side then r.final.right.atIndex else r.final.left.atIndex) < A.length)
    (ptr : s.reg src = contact x r (if side then 1 else 0)) (dst : Fin R) :
    (resolveContactRoutine src dst).Runs s
      (s.put dst (tag (if side then r.final.right.atIndex else r.final.left.atIndex))) 1 s.size := by
  apply resolveContactRoutine_read hc hi
  cases side <;> simpa +decide [contact] using ptr

/-- The lane ordering identifies the returned word with the table entry for
the corresponding source point. The table may live in a framed subheap. -/
theorem resolveContactRoutine_index {d : Directory} {J : Inputs} {loc : LocatorTable}
    {h : Rows 10} (idx : Arc.Index d J loc h) (side : Bool)
    (hc : PtrChainTagged s.heap a tag A) (hi : i < A.length)
    (ptr : s.reg src = .ptr (a i)) (dst : Fin R)
    {k : ℕ} (hk : k < (J.side side).length)
    (back : tag i = .ptr (atAddr ((idx.lane side).map DirectLinks.Site.addr) k)) :
    let p := (J.side side)[k]
    (resolveContactRoutine src dst).Runs s (s.put dst (.ptr (loc.locate p))) 1 s.size ∧
      (p ∈ J.visible → loc.deref (loc.locate p) = some p ∧
        ∃ row, h.lookup (loc.locate p) = some row ∧ row 0 = .ptr (d.base p)) := by
  intro p
  have eq : tag i = .ptr (loc.locate p) := by
    rw [back,idx.handles]
    simp [atAddr,hk,p]
  refine ⟨by rw [← eq]; exact resolveContactRoutine_read hc hi ptr dst,?_⟩
  intro mem
  obtain ⟨_,v,_,_,_,_,lk,base,_⟩ := idx.rows p mem
  exact ⟨idx.valid _ mem,v,lk,base⟩

end DCH.Unified.Merger.TaggedBridgeSearch
