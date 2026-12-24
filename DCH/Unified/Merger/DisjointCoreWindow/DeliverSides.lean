module
public import DCH.Unified.Merger.DisjointCoreWindow.BothRanges
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace SideQueue

open Cursor (keys At Published)
open WindowQueue (Rows)

variable {s t : Store R_win 10} {h g f : Heap} {zs : List SiteData} {b : Bool}
  {ws : Bool → Interval}

theorem published_at {tab : Bool → Cursor.Ends} (rows : Published tab g zs)
    {z : SiteData} (m : z ∈ zs) :
    ∃ p q next, let e := tab (!z.polarity)
      At g z p q next e.head e.tail e.west e.east := by
  induction zs with
  | nil => contradiction
  | cons u zs ih =>
    obtain ⟨⟨_,_,rd⟩,tail⟩ := rows
    rcases List.mem_cons.mp m with rfl|hit
    · exact ⟨_,_,_,rd⟩
    exact ih tail hit

structure Delivered (s t : Store R_win 10) (h g : Heap) (zs : List SiteData)
    (ws : Bool → Interval) (b : Bool) : Prop where
  keys_eq : t.heap.keys = s.heap.keys
  away : ∀ i ∉ zs.flatMap keys, g.lookup i = h.lookup i
  published : ∀ d, Published (table ws) g (side zs d)
  intervals : ∀ d, ∀ z ∈ side zs d, ∃ p q next,
    let w := ws (!d)
    At g z p q next (Cursor.first (w.body ++ w.hi :: w.post))
      (Cursor.last ((w.pre ++ [w.lo]) ++ w.body)) (Cursor.last (w.pre ++ [w.lo]))
      (Cursor.first (w.hi :: w.post))
  small : (side zs false).length + (side zs true).length ≤ 32
  unique : ((side zs false ++ side zs true).flatMap keys).Nodup
  directory : t.reg (Handoff.cell 33) = s.reg (win 19)
  hull : t.reg (win 20) = s.reg (win 20) ∧ t.reg (win 21) = s.reg (win 21)
  first : ∃ v, v.heap = t.heap ∧ Active v t zs b
  second : ∃ u, (activate (!b)).Runs t u 33 t.size ∧ u.heap = t.heap ∧ Active t u zs (!b)

def deliver (b : Bool) : Routine R_win 10 :=
  .seq (win 8) (readBoth b) (.seq (win 8) publishBoth (activate b))

theorem deliver_runs (sp : Split s.heap h f) (rows : Rows h zs)
    (nd : (zs.flatMap keys).Nodup) (small : zs.length ≤ 32)
    (cur : s.reg (win 1) = front (zs.map SiteData.addr)) (rd : Both (windowBank s) b ws) :
    ∃ t g, (deliver b).Runs s t 3611 s.size ∧ Split t.heap g f ∧ Delivered s t h g zs ws b := by
  obtain ⟨y,read,heap,eq,keep⟩ := readBoth_runs rd
  obtain ⟨v,g,pub,part,res,ks⟩ := publishBoth_runs (s:=y) (heap.symm ▸ sp) rows nd small
    ((keep 1 (by decide)).trans cur)
  rw [eq] at res
  obtain ⟨t,init,hp,active⟩ := activate_runs res.heads b
  have run := (Routine.seq_runs (win 8) pub init).mono le_rfl (max_le le_rfl pub.output_size)
  refine ⟨t,g,(Routine.seq_runs (win 8) read run).mono le_rfl (max_le le_rfl read.output_size),
    hp.symm ▸ part,⟨by rw [hp,ks,heap],res.away,res.rows,?_,res.small,res.unique,?_,?_,
    ⟨v,hp.symm,active⟩,activate_runs active.heads (!b)⟩⟩
  · intro d z m
    have at_ := published_at (res.rows d) m
    rw [(uniform m).1] at at_
    exact at_
  · simpa [Store.put] using active.ready.directory.trans
      (show (v.put (win 1) (v.reg (win (head b)))).reg (win 19) = s.reg (win 19) from
        res.saved.trans (keep _ (by decide)))
  exact ⟨active.ready.hull.1.trans (res.hull.1.trans (keep 20 (by decide))),
    active.ready.hull.2.trans (res.hull.2.trans (keep 21 (by decide)))⟩

end SideQueue
end DCH.Unified.Merger.DisjointCoreWindow
