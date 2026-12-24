module
public import DCH.Unified.Merger.DisjointCoreWindow.PhaseHandoff
public import DCH.Unified.Merger.DisjointCoreWindow.CursorRun
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace Cursor

open WindowQueue (Rows)

variable {s t : Store R_win 10} {h f : Heap} {zs : List SiteData} {table : Bool → Ends}
  {lane : Bool → List Loc}

def Valid (table : Bool → Ends) (lane : Bool → List Loc) :=
  ∀ d, Slice (lane d) (table d).head (table d).tail (table d).west (table d).east

theorem Published.read (pub : Published table h zs) (valid : Valid table lane)
    {z : SiteData} (m : z ∈ zs) :
    ∃ p q next head tail west east, At h z p q next head tail west east ∧
      Slice (lane (!z.polarity)) head tail west east := by
  induction zs with
  | nil => contradiction
  | cons a zs ih =>
    obtain ⟨⟨_,_,rd⟩,rest⟩ := pub
    rcases List.mem_cons.mp m with rfl|inside
    · exact ⟨_,_,_,_,_,_,_,rd,valid _⟩
    exact ih rest inside

def finish : Routine R_win 10 := .seq (win 8) routine Handoff.prepare

structure Delivered (s t : Store R_win 10) (h g : Heap) (zs : List SiteData) : Prop where
  keys : g.keys = h.keys
  rows : Published (ranges (windowBank s)) g zs
  away : ∀ i ∉ zs.flatMap Cursor.keys, g.lookup i = h.lookup i
  head : t.reg (win 0) = front (zs.map SiteData.addr)
  directory : t.reg (Handoff.cell 33) = s.reg (win 19)
  hull : t.reg (win 20) = s.reg (win 20) ∧ t.reg (win 21) = s.reg (win 21)
  flags : Handoff.HeadFlags t zs
  initial : t.reg (Handoff.cell 3) = .nil
  zero : t.reg (Handoff.cell 9) = .nil
  retired : t.reg (Handoff.cell 29) = .nil
  jobs : t.reg (Handoff.cell 25) = .nil
  retained : t.reg (Handoff.cell 31) = .nil
  forward : t.reg (Handoff.cell 24) = .nil
  previous : t.reg (Handoff.cell 2) = .nil
  events : t.reg (Handoff.cell 13) = .nil
  spans : t.reg (Handoff.cell 30) = .nil
  emit : ∀ i : Fin 10, i.val < 3 → t.reg (Handoff.cell ⟨10+i.val,by omega⟩) = .nil

theorem finish_runs (part : Split s.heap h f) (rows : Rows h zs)
    (nd : (zs.flatMap keys).Nodup) (head : s.reg (win 1) = front (zs.map SiteData.addr))
    (small : zs.length ≤ 32) :
    ∃ t g, finish.Runs s t 1655 s.size ∧ Split t.heap g f ∧ Delivered s t h g zs ∧
      t.heap.keys = s.heap.keys := by
  obtain ⟨v,g,one,sp,ks,pub,away,keep,_⟩ := routine_runs part head rows nd small
  have current := (keep 1 (by decide)).trans head
  obtain ⟨t,two,hp,init,flags⟩ := Handoff.prepare_runs sp pub current
  refine ⟨t,g,(Routine.seq_runs (win 8) one two).mono le_rfl (max_le le_rfl one.output_size),
    by rw [hp];exact sp,⟨ks,pub,away,init.head.trans current,
    init.directory.trans (keep 19 (by decide)),⟨init.hull.1.trans (keep 20 (by decide)),
      init.hull.2.trans (keep 21 (by decide))⟩,flags,init.initial,init.zero,init.retired,
    init.jobs,init.retained,init.forward,init.previous,init.events,init.spans,?_⟩,?_⟩
  · intro i lt
    have e : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases e with rfl | rfl | rfl
    · exact init.emit.1
    · exact init.emit.2.1
    exact init.emit.2.2
  rw [hp,sp.eq,part.eq,Finmap.keys_union,Finmap.keys_union,ks]

end Cursor

end DCH.Unified.Merger.DisjointCoreWindow
