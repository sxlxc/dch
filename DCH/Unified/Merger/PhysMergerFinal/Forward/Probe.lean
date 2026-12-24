module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Detect
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Forward
open TwoPhaseEngine TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

open FingerTree24Mut (Step)

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}


variable {a b : Loc} {east : Bool}

open FingerTree24Mut (Item Tree24Model)
variable {vs : List Loc} {xs : List Item} {o : Heap} {d : Span}

open Contact (Bank)
open GuardWindowBridge Schedule

variable {bottom : Word}
def probe : Routine (R_tp+R_tp) 10 :=
  .seq (Fin.castAdd R_tp (port 27)) (popProbe.bank R_tp)
    (ifEq (Fin.castAdd R_tp (port 0)) (Fin.castAdd R_tp (slot (arg 8))) (.skip _ _)
      (Banks.feed (.skip _ _) detect (port 0) (port 0)))


theorem probe_runs (src : Source x sd τ s j w g n)
    (q : PayloadQuery j.state j.a j.d) (W : EdgeWindows S (discretize T H))
    (model : RoofSite S T (discretize T H) H j.a.point.1 j.d.point.1)
    (sight : j.z.inner ≠ [] → Sight j τ g h loc start) (scratch : Fin R_tp → Word)
    (idx : Index x (!sd) h τ vs xs o) (data : Ribbon.Scanner x sd τ h S T H loc)
    (access : Ribbon.Locator x (!sd) τ loc) (layout : Layout base s (j::js) [] bottom)
    (inc : Seed.Contains o base) (hold : d.Holds τ vs j.a.point.1 j.d.point.1)
    (at_ : At ⟨scratch,s.heap⟩ xs d) :
    let input := Banks.store s.reg scratch s.heap
    ∃ (t y : State) (k extra : ℕ) (sites : List SiteData),
      let out := Banks.store t.reg y.reg y.heap
      probe.Runs input out (k+66+extra) (j.cap s) ∧
      SweepAudit probe input out (k+66+extra) (j.cap s) ∧
      TreeBill.Trace (siteReserve j.z) (archiveReserve sites) [(k,opFee)] ∧
      ((∃ z, ∃ stop : PayloadPause q, sites = [z] ∧ Parked x sd τ (Phase.ready s w) t j w z stop ∧
        t.reg (port 0) = t.reg (slot (arg 8)) ∧ y = ⟨scratch,t.heap⟩ ∧ extra = 0) ∨
      (∃ i, ∃ l r : ColumnRay.Shot, ∃ free : q.colors.Uncolored (i+1), ∃ e f ls rs mid count m,
        let v := j.state.rows.get i free.real.2
        sites = [l.site,r.site] ∧ Fork s t j w g n i l r ∧
        t.reg (port 0) ≠ t.reg (slot (arg 8)) ∧
        Children W j.a j.d v (j.state.rows.left (i+1) free.real.2)
          (j.state.rows.right (i+1) free.real.2) e f ls rs mid count ∧
        extra = 3 + (d.cost m + detectFee) ∧
        y.reg (port 0) = .ptr l.site.addr ∧ bankRegs y 10 = .ptr l.site.addr ∧
        bankRegs y 11 = .ptr r.site.addr ∧
        y.reg (port 14) = Shadow.bit (!mid.isEmpty) ∧
        ((!mid.isEmpty) = true → FacingPorts y l r) ∧
        y.heap = (if !mid.isEmpty then flagged l r t.heap else t.heap) ∧
        Divided y xs m ∧ Divides d τ vs j.a.point.1 j.d.point.1 v.p m ∧
        ((!mid.isEmpty) = true → ∃ u ∈ j.z.inner, u.eval τ = v.p ∧ Wing.Found true T ∅ τ loc u y ∧ bankRegs y 6 = .ptr u.cache) ∧
        ((!mid.isEmpty) = false → Located x (!sd) τ y v.p) ∧
        1 + probeBudget S j.a.point.1 e.point.1 + probeBudget S f.point.1 j.d.point.1 ≤ j.budget ∧ Access.Origins (x.lane sd) [l.site,r.site])) := by
  intro input
  obtain ⟨t,k,sites,go,pay,result⟩ := src.dispatch q
  have bill : TreeBill.Trace (siteReserve j.z) (archiveReserve sites) [(k,opFee)] :=
    .cons (TreeBill.weighted (by rw [←Nat.add_assoc];exact pay)) (.nil _)
  let mid := Banks.store t.reg scratch t.heap
  have first := popProbe.bank_runs scratch go
  rcases result with ⟨z,stop,eq,parked,same⟩|⟨i,l,r,free,fork,eq,ne,ori⟩
  · have test : mid.reg (Fin.castAdd R_tp (port 0)) = mid.reg (Fin.castAdd R_tp (slot (arg 8))) :=
      by simp [mid,same]
    have run : probe.Runs input mid (k+66+0) (j.cap s) :=
      (Routine.seq_runs _ first (ifEq_true test (Routine.skip_runs _))).mono le_rfl
        (max_le le_rfl (max_le go.output_size go.output_size))
    exact ⟨t,⟨scratch,t.heap⟩,k,0,sites,run,sweep_audit run,bill,.inl ⟨z,stop,eq,parked,same,rfl,rfl⟩⟩
  have test : mid.reg (Fin.castAdd R_tp (port 0)) ≠ mid.reg (Fin.castAdd R_tp (slot (arg 8))) :=
    by simp [mid,ne]
  obtain ⟨u,bank,kept,br,more⟩ := id fork
  obtain ⟨_,hi,_⟩ := br.geometry free src.rows src.points
  have vis := sight (List.ne_nil_of_mem (List.getElem_mem hi))
  have sub : Seed.Contains o t.heap := fun _ _ lk => br.sub _ _ (fork.interior layout _ _ (inc _ _ lk))
  let a := Store.put (⟨scratch,t.heap⟩ : State) (port 0) (t.reg (port 0))
  have head : a.reg (port 0) = .ptr l.site.addr := by simp [a,Store.put];exact br.head
  have here : At a xs d := by
    simpa [At,a,bankRegs,Fusion.reg_saved,Store.put,apart] using at_
  obtain ⟨y,m,e,f,ls,rs,bs,count,kids,det,pl,left,pr,bit,ports,hp,div,split,found,clear,dec⟩ :=
    detect_runs (u:=a) W fork src free model vis data access idx sub rfl head here hold
  have call := Banks.feed_runs (b:=scratch) (port 0) (port 0) (Routine.skip_runs t) det
  let extra := 3 + (d.cost m + detectFee)
  have run : probe.Runs input (Banks.store t.reg y.reg y.heap) (k+66+extra) (j.cap s) :=
    (Routine.seq_runs _ first (ifEq_false (P:=.skip _ _) test call)).mono
      (by unfold extra;omega) (max_le le_rfl (max_le go.output_size (max_le go.output_size (max_le go.output_size go.output_size))))
  exact ⟨t,y,k,extra,sites,run,sweep_audit run,bill,
    .inr ⟨i,l,r,free,e,f,ls,rs,bs,count,m,eq,⟨u,bank,kept,br,more⟩,
      ne,kids,rfl,pl,left,pr,bit,ports,hp,div,split,found,clear,dec,ori⟩⟩


end DCH.Unified.Merger.PhysMergerFinal.Start.Forward
