module
public import DCH.Unified.Merger.TwoPhaseEngine.ProbeColors
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : ReachableScan D r I J K G u b flip p xs f s}


namespace Refine
open CertRefine Archive
open SplitterFast (fastSplitter)

variable {S T : Finset Point} {H : Finset Shortcut} {a d : SiteEnd S T H}
  {z : SiteData} {c : ProtectedColoring z.entries.length} {u : PayloadState S}
  {query : PayloadQuery u a d} {s' t : State} {g h : Heap} {x : Data}
  {l lowWord highWord w prev next : Word} {n : ℕ}

theorem pause_clean {root : Word} {q : ℕ} {v : Heap}
    (ready : Archive.Detached g z) (nd : z.ids.Nodup)
    (lines : ∀ l, l ∈ z.lo.line ∨ l ∈ z.hi.line → g.lookup l.addr = some (lineRow l))
    (closed : fastSplitter.closed root z.entries c q h)
    (part : Split v h (Archive.clean g (suspend z root q h) prev next)) :
    Clean v (suspend z root q h) := by
  have sub := ColumnRay.included part.eq part.sep
  refine ⟨⟨prev,next,sub _ _ (Finmap.lookup_insert _)⟩,sub _ _ ?_,sub _ _ ?_,?_,
    fun _ _ r => part.read r,rfl,c,closed⟩
  · change (Archive.clean g (suspend z root q h) prev next).lookup z.lo.addr = _
    exact (Finmap.lookup_insert_of_ne _ ready.left.symm).trans
      ((Finmap.lookup_insert_of_ne _ ready.distinct).trans (Finmap.lookup_insert _))
  · exact (Finmap.lookup_insert_of_ne _ ready.right.symm).trans (Finmap.lookup_insert _)
  intro line m
  have off := Opening.line_off (zs:=[z]) (by simpa using nd) List.mem_cons_self
    (Opening.line_mem (z:=z) (l:=line) m)
  simp [Cursor.keys] at off
  exact sub _ _ ((Finmap.lookup_insert_of_ne _ off.1).trans
    ((Finmap.lookup_insert_of_ne _ off.2.2).trans
      ((Finmap.lookup_insert_of_ne _ off.2.1).trans (lines line m))))

theorem pause_other {root : Word} {q : ℕ} {v : Heap}
    (part : Split v h (Archive.clean g (suspend z root q h) prev next))
    (i : ℕ) (off : i ∉ [z.addr,z.lo.addr,z.hi.addr]) :
    ∀ row, g.lookup i = some row → v.lookup i = some row := by
  simp at off
  intro row rd
  exact ColumnRay.included part.eq part.sep _ _ ((Finmap.lookup_insert_of_ne _ off.1).trans
    ((Finmap.lookup_insert_of_ne _ off.2.2).trans
      ((Finmap.lookup_insert_of_ne _ off.2.1).trans rd)))


end Refine

end DCH.Unified.Merger.TwoPhaseEngine
