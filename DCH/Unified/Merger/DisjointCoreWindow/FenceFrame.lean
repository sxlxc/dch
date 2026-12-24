module
public import DCH.Unified.Merger.DisjointCoreWindow.FenceSetup
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow.RetireQueue
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open SideQueue SearchBounds
variable {s t v w : Store R_win 10} {x data : Data} {f : Heap} {zs : List SiteData}
  {r : ℕ} {b : Bool} {a : Anchors} {lo hi : Loc}

theorem initialized (rd : Ready s t) (init : Handoff.Initialized w s) :
    Handoff.Initialized w t := by
  exact ⟨(rd.low 0 (by decide)).trans init.head,
    (rd.keep 33 (by decide)).trans init.directory,(rd.keep 3 (by decide)).trans init.initial,
    (rd.keep 9 (by decide)).trans init.zero,(rd.keep 29 (by decide)).trans init.retired,
    (rd.keep 25 (by decide)).trans init.jobs,(rd.keep 31 (by decide)).trans init.retained,
    (rd.keep 24 (by decide)).trans init.forward,(rd.keep 2 (by decide)).trans init.previous,
    (rd.keep 13 (by decide)).trans init.events,(rd.keep 30 (by decide)).trans init.spans,
    ⟨(rd.keep 10 (by decide)).trans init.emit.1,(rd.keep 11 (by decide)).trans init.emit.2.1,
      (rd.keep 12 (by decide)).trans init.emit.2.2⟩,
    (rd.low 20 (by decide)).trans init.hull.1,(rd.low 21 (by decide)).trans init.hull.2⟩

theorem active (rd : Ready s t) (act : Active w s zs b) : Active w t zs b := by
  refine ⟨initialized rd act.ready,fun d =>
    (rd.low (head d) (by cases d <;> decide)).trans (act.heads d),
    (rd.low 0 (by decide)).trans act.current,?_,?_⟩
  · intro z m
    rw [rd.keep 1 (by decide),rd.keep 4 (by decide)]
    exact act.headFlags _ m
  intro z m
  rw [rd.keep 1 (by decide),rd.keep 4 (by decide)]
  exact act.allFlags _ m

theorem Stationary.setup (st : Stationary x data r b a lo hi zs f v w s) (rd : Ready s t) :
    Stationary x data r b a lo hi zs f v w t := by
  obtain ⟨g,k,h,u,part,sep,log,hp,act,rows,closed,ext,chains,decks,es,τ,A,B,tape,past⟩ := st.frame
  refine ⟨st.uniform,st.small,st.balance,(rd.low 0 (by decide)).trans st.current,
    (rd.keep 29 (by decide)).trans st.retired,
    ⟨(rd.low 20 (by decide)).trans st.hull.1,(rd.low 21 (by decide)).trans st.hull.2⟩,
    g,k,h,u,rd.heap.symm ▸ part,sep,log,rd.heap.trans hp,active rd act,rows,closed,ext,
    chains,decks,es,τ,A,B,?_,past⟩
  rw [rd.keep 33 (by decide)]
  exact tape

end DCH.Unified.Merger.DisjointCoreWindow.RetireQueue
