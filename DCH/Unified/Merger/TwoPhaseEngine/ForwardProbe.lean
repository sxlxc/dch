module
public import DCH.Unified.Merger.TwoPhaseEngine.SplitDetect
public import DCH.Unified.Merger.TwoPhaseEngine.CellAdvance
public import DCH.Unified.Merger.TwoPhaseEngine.OrderedPatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

/-- Dispatch in the worklist bank. Only a split transfers the child head
to the second bank, leaving the feed registers intact during detection. -/
def forwardProbe : Routine (R_tp+R_tp) 10 :=
  .seq (Fin.castAdd R_tp (port 27)) (popProbe.bank R_tp)
    (ifEq (Fin.castAdd R_tp (port 0)) (Fin.castAdd R_tp (slot (arg 8))) (.skip _ _)
      (Banks.feed (.skip _ _) detectSplit (port 0) (port 0)))

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s : State} {j : Job S T H} {x : Data} {g h : Heap} {w : Word} {n : ℕ}
  {loc : Point → Loc} {start : Point}

/-- The low cursor and the search rows are specified before the split.
A pause on an empty payload requires no cursor. -/
structure Sight (j : Job S T H) (τ : Params) (g h : Heap) (loc : Point → Loc)
    (start : Point) : Prop where
  cursor : field g j.z.addr 7 = .ptr (loc start).addr
  read : ∃ e, h.lookup (loc start).addr = some e ∧ e 2 = .ptr (loc start).cache
  path : Wing.RawPath true T τ h loc
  sub : Seed.Contains h (g.erase j.z.addr)
  cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T)
  mem : start ∈ ClippedChain T ∅
  le : start.1 ≤ j.a.point.1
  cached : ∀ v ∈ j.z.inner, TaggedPointRow h v.cache v.point
  xs : ∀ v ∈ j.z.inner, ∀ p ∈ ClippedChain T ∅, Exact.XSign true (Exact.point v) τ (loc p)
  ss : ∀ v ∈ j.z.inner, ∀ p q, Adjacent (ClippedChain T ∅) p q →
    Exact.SideSign true (Exact.point v) τ (loc p) (loc q)

theorem forwardProbe_runs (src : Source x sd τ s j w g n)
    (q : PayloadQuery j.state j.a j.d) (W : EdgeWindows S (discretize T H))
    (model : RoofSite S T (discretize T H) H j.a.point.1 j.d.point.1)
    (sight : j.z.inner ≠ [] → Sight j τ g h loc start) (scratch : Fin R_tp → Word) :
    let input := Banks.store s.reg scratch s.heap
    ∃ (t y : State) (k extra : ℕ) (sites : List SiteData),
      let out := Banks.store t.reg y.reg y.heap
      forwardProbe.Runs input out (k+66+extra) (j.cap s) ∧
      SweepAudit forwardProbe input out (k+66+extra) (j.cap s) ∧
      TreeBill.Trace (siteReserve j.z) (archiveReserve sites) [(k,opFee)] ∧
      ((∃ z, ∃ stop : PayloadPause q, sites = [z] ∧ Parked x sd τ (Phase.ready s w) t j w z stop ∧
        t.reg (port 0) = t.reg (slot (arg 8)) ∧ y = ⟨scratch,t.heap⟩ ∧ extra = 0) ∨
      (∃ i, ∃ l r : ColumnRay.Shot, ∃ free : q.colors.Uncolored (i+1), ∃ e f ls rs mid count,
        let v := j.state.rows.get i free.real.2
        sites = [l.site,r.site] ∧ Fork s t j w g n i l r ∧
        t.reg (port 0) ≠ t.reg (slot (arg 8)) ∧
        Children W j.a j.d v (j.state.rows.left (i+1) free.real.2)
          (j.state.rows.right (i+1) free.real.2) e f ls rs mid count ∧
        extra = 3 + (classifyFee T H start v.p + 1 + 14) ∧
        y.reg (port 0) = .ptr l.site.addr ∧ bankRegs y 10 = .ptr l.site.addr ∧
        bankRegs y 11 = .ptr r.site.addr ∧
        y.reg (port 14) = Shadow.bit (!mid.isEmpty) ∧
        ((!mid.isEmpty) = true → FacingPorts y l r) ∧
        y.heap = (if !mid.isEmpty then flagged l r t.heap else t.heap) ∧
        Changes [(l.bound true).addr,(r.bound false).addr] t.heap y.heap ∧
        (∃ u ∈ j.z.inner, u.eval τ = v.p ∧ Wing.Found true T ∅ τ loc u y ∧ bankRegs y 6 = .ptr u.cache) ∧
        1 + probeBudget S j.a.point.1 e.point.1 + probeBudget S f.point.1 j.d.point.1 ≤ j.budget)) := by
  intro input
  obtain ⟨t,k,sites,go,pay,result⟩ := src.dispatch q
  have bill : TreeBill.Trace (siteReserve j.z) (archiveReserve sites) [(k,opFee)] :=
    .cons (TreeBill.weighted (by rw [←Nat.add_assoc];exact pay)) (.nil _)
  let mid := Banks.store t.reg scratch t.heap
  have first := popProbe.bank_runs scratch go
  rcases result with ⟨z,stop,eq,parked,same⟩|⟨i,l,r,free,fork,eq,ne,_⟩
  · have test : mid.reg (Fin.castAdd R_tp (port 0)) = mid.reg (Fin.castAdd R_tp (slot (arg 8))) :=
      by simp [mid,same]
    have run : forwardProbe.Runs input mid (k+66+0) (j.cap s) :=
      (Routine.seq_runs _ first (ifEq_true test (Routine.skip_runs _))).mono le_rfl
        (max_le le_rfl (max_le go.output_size go.output_size))
    exact ⟨t,⟨scratch,t.heap⟩,k,0,sites,run,sweep_audit run,bill,.inl ⟨z,stop,eq,parked,same,rfl,rfl⟩⟩
  have test : mid.reg (Fin.castAdd R_tp (port 0)) ≠ mid.reg (Fin.castAdd R_tp (slot (arg 8))) :=
    by simp [mid,ne]
  obtain ⟨u,bank,kept,br,more⟩ := fork
  obtain ⟨_,hi,_⟩ := br.geometry free src.rows src.points
  have vis := sight (List.ne_nil_of_mem (List.getElem_mem hi))
  have sub : Seed.Contains h t.heap := fun _ _ lk => br.sub _ _ (vis.sub _ _ lk)
  obtain ⟨_,lk,cache⟩ := vis.read
  let a := Store.put (⟨scratch,t.heap⟩ : State) (port 0) (t.reg (port 0))
  have head : a.reg (port 0) = .ptr l.site.addr := by simp [a,Store.put];exact br.head
  obtain ⟨y,e,f,ls,rs,bs,count,kids,detect,_,pl,left,pr,bit,ports,hp,changes,found,dec⟩ :=
    br.detect (s:=a) W free src.rows src.points model rfl head (br.west.trans vis.cursor)
      ⟨_,sub _ _ lk,cache⟩ vis.path sub vis.cuts vis.mem vis.le vis.cached vis.xs vis.ss
  have call := Banks.feed_runs (b:=scratch) (port 0) (port 0) (Routine.skip_runs t) detect
  let extra := 3 + (classifyFee T H start (j.state.rows.get i free.real.2).p + 1 + 14)
  have run : forwardProbe.Runs input (Banks.store t.reg y.reg y.heap) (k+66+extra) (j.cap s) :=
    (Routine.seq_runs _ first (ifEq_false (P:=.skip _ _) test call)).mono
      (by unfold extra;omega) (max_le le_rfl (max_le go.output_size (max_le go.output_size (max_le go.output_size go.output_size))))
  exact ⟨t,y,k,extra,sites,run,sweep_audit run,bill,
    .inr ⟨i,l,r,free,e,f,ls,rs,bs,count,eq,⟨u,bank,kept,br,more⟩,
      ne,kids,rfl,pl,left,pr,bit,ports,hp,changes,found,dec⟩⟩

end DCH.Unified.Merger.TwoPhaseEngine.Refine
