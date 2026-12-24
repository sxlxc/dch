module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanBoundary
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}

open Contact GuardWindowBridge Schedule
open FingerTree24Mut (Step)
variable {u : State} {p d : ColumnRay.Shot} {z w' : Crossing.Contact}
  {e f : EdgeEquality S T H} {a b : Event} {xs : List Event}

def fetchTickets : Step R_tp 10 := .seqList [
  .read (slot (Emit.source 3)) 3 (port 1),.read (port 1) 2 (slot (arg 6)),
  .read (slot (Emit.source 3)) 2 (slot (Emit.source 2))]

def tickets (s : State) (a b : Event) :=
  ((s.put (port 1) (.ptr a.slot)).put (slot (arg 6)) (a.row 2)).put (slot (Emit.source 2)) (b.row 2)

theorem fetchTickets_runs (log : Log s.heap (b::a::xs))
    (pos : saved s (Emit.source 3) = headE (b::a::xs)) :
    (fetchTickets.toRoutine (port 27)).Runs s (tickets s a b) 5 s.size := by
  have prev : b.row 3 = .ptr a.slot := log.links [] _ _ rfl
  change s.reg (slot (Emit.source 3)) = .ptr b.slot at pos
  refine (Step.sound _ _ ?_).1
  simp (disch := first | apply Fusion.slots_ne;decide | exact apart _ _)
    [fetchTickets,Step.exec,Step.seqList,tickets,Store.put,pos,log.live b (by simp),
      log.live a (by simp),prev]

def installBoth : Machine := .seq (port 27) (fetchTickets.toRoutine (port 27))
  (.seq (port 27) (setBound false) (.seq (port 27)
    (rCopy (slot (arg 6)) (slot (Emit.source 2))) (setBound true)))

def StablePort (i : Fin R_core) := i = arg 1 ∨ i = arg 3 ∨ i = arg 4 ∨ i = arg 9

theorem installBoth_runs (log : Log s.heap (b::a::xs)) (pos : saved s (Emit.source 3) = headE (b::a::xs))
    (west : BoundaryData s.heap p true z τ e a) (east : BoundaryData s.heap d false w' τ f b)
    (left : saved s (arg 5) = .ptr p.site.addr) (right : saved s anchor = .ptr d.site.addr)
    (sep : (p.cells true).Disjoint (d.cells false))
    (outside : z.query.sep ∉ d.cells false) (cache : z.source.cache ∉ d.cells false) :
    ∃ t h, installBoth.Runs s t 79 s.size ∧ Hardware.Audited installBoth s t 79 s.size ∧
      Changes (d.cells false) s.heap h ∧ Changes (p.cells true) h t.heap ∧
      Patched t.heap p true z τ e ∧ Patched t.heap d false w' τ f ∧
      saved t (Emit.source 3) = headE (b::a::xs) ∧ saved t (arg 5) = .ptr p.site.addr ∧
      ∀ i, StablePort i → saved t i = saved s i := by
  have one := fetchTickets_runs log pos
  let v := tickets s a b
  have get (i : Fin R_core) (hi : i.val ≠ (arg 6).val) (hj : i.val ≠ (Emit.source 2).val) :
      saved v i = saved s i := by
    simp only [v,tickets,Fusion.reg_saved,Store.put,Function.update_of_ne (Fusion.slots_ne hi),
      Function.update_of_ne (Fusion.slots_ne hj),Function.update_of_ne (apart _ _)]
  have cur : saved v (Emit.source 2) = .ptr w'.query.sep := by
    simp [v,tickets,Fusion.reg_saved,Store.put,east.sep]
  obtain ⟨u,two,sv,chg,out⟩ := setBound_runs (s:=v) east.mark
    ((get anchor (by decide) (by decide)).trans right) cur east.data east.line east.geom
  have next := west.keep chg sep outside cache
  have cp := rCopy_runs u (slot (arg 6)) (slot (Emit.source 2))
  let y := u.put (slot (Emit.source 2)) (u.reg (slot (arg 6)))
  have move (i : Fin R_core) (hi : i.val ≠ (Emit.source 2).val) : saved y i = saved v i := by
    rw [←sv]
    simp only [y,Fusion.reg_saved,Store.put,Function.update_of_ne (Fusion.slots_ne hi)]
  have addr : saved y (Emit.source 2) = .ptr z.query.sep := by
    have rd : saved u (arg 6) = .ptr z.query.sep := by
      rw [sv]
      simp (disch := apply Fusion.slots_ne;decide) [v,tickets,Fusion.reg_saved,Store.put,west.sep]
    simp only [y,Fusion.reg_saved,Store.put,Function.update_self]
    exact rd
  obtain ⟨t,last,bank,change_,done_⟩ := setBound_runs (s:=y) next.mark
    ((move _ (by decide)).trans ((get _ (by decide) (by decide)).trans left)) addr next.data next.line next.geom
  have size : u.size ≤ s.size := two.output_size
  have run : installBoth.Runs s t 79 s.size :=
    (Routine.seq_runs _ one (Routine.seq_runs _ two (Routine.seq_runs _ cp last))).mono le_rfl
      (max_le le_rfl (max_le le_rfl (max_le size size)))
  refine ⟨_,_,run,Hardware.audited run,chg,change_,done_,out.keep change_ sep.symm,?_,?_,?_⟩
  · rw [bank,move _ (by decide),get _ (by decide) (by decide),pos]
  · rw [bank,move _ (by decide),get _ (by decide) (by decide),left]
  rintro i (rfl|rfl|rfl|rfl) <;> rw [bank,move _ (by decide),get _ (by decide) (by decide)]

end DCH.Unified.Merger.TwoPhaseEngine.Refine
