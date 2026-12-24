module
public import DCH.Unified.Merger.TwoPhaseEngine.ForwardResult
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

/-- A round of the first pass. A detected inversion leaves the search
bank positioned for a scan, without shooting either ordinary ray. -/
theorem forwardRound_runs (src : Source x sd τ s j w g n)
    (layout : Layout base s (j::js) done)
    (q : PayloadQuery j.state j.a j.d) (W : EdgeWindows S (discretize T H))
    (model : RoofSite S T (discretize T H) H j.a.point.1 j.d.point.1)
    (sight : j.z.inner ≠ [] → Sight j τ g h loc start)
    (windows : ∀ {t i l r c}, Fork s t j w g n i l r →
      ∀ free : q.colors.Uncolored (i+1), Fits j c i free.real.2 →
        NormalWindow x sd τ loc c t.heap l r)
    (pin : PinnedLane x h (!sd)) (scratch : Fin R_tp → Word) :
    let input := Banks.store s.reg scratch s.heap
    ∃ out k cost after_, forwardRound.Runs input out (k+cost) (j.cap s) ∧
      SweepAudit forwardRound input out (k+cost) (j.cap s) ∧
      TreeBill.Trace (reserve (j::js) done) after_ [(k,opFee)] ∧
      RoundResult x sd τ base s j js done w g n q W loc start out after_ cost := by
  intro input
  obtain ⟨t,y,k,extra,sites,go,_,bill,ans⟩ := forwardProbe_runs src q W model sight scratch
  change forwardProbe.Runs input (twin t y) _ _ at go
  rcases ans with ⟨z,stop,rfl,park,eq,rfl,rfl⟩|
    ⟨i,l,r,free,e,f,ls,rs,mid,count,rfl,fork,ne,kids,rfl,_,pl,pr,bit,ports,hp,_,found,dec⟩
  · have run := forward_round go (route_park eq)
    refine ⟨_,k,68,_,run.mono (by omega) le_rfl,?_,trace_frame bill ?_,
      .paused stop park (layout.pause park) (.paused stop src.ord src.rows)⟩
    · exact sweep_audit (run.mono (by omega) le_rfl)
    simp [reserve,archiveReserve];omega
  cases kids with
  | selected c org left right =>
    have fits : Fits j c i free.real.2 := ⟨org,left,right⟩
    have same : y.heap = t.heap := hp
    have nz : j.z.inner ≠ [] := by obtain ⟨_,m,_⟩ := found;exact List.ne_nil_of_mem m
    obtain ⟨a,b,u,v,push,after_,bank,hi,lo,rl,rr,_⟩ := fork.pushNormal_runs src layout free fits
      (sight nz).path same pl pr (by
        obtain ⟨z,m,eq,h,_⟩ := found;exact ⟨z,m,eq,h⟩) pin (windows fork free fits)
    have size : y.size = t.size := congrArg (fun h : Heap => h.keys.card) same
    rw [←size] at push
    have run := forward_round go (fork.route (inv:=false) ne bit push)
    let cost := 87 + classifyFee T H start c.origin + normalCost c
    have step : forwardRound.Runs input (Banks.store a.reg b a.heap) (k+cost) (j.cap s) :=
      run.mono (by unfold cost;rw [org];omega) le_rfl
    have fixed : Fixed s a := by
      obtain ⟨_,pop,held,_⟩ := fork
      intro m hm
      rw [bank,held,pop,Phase.ready_fixed _ _ _ hm]
    refine ⟨_,_,_,_,step,sweep_audit step,trace_frame bill ?_,
      .selected free fits after_ fixed hi lo dec⟩
    simp only [reserve,archiveReserve,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      eastJob,westJob,rl,rr]
    omega
  | inverted e f hit =>
    obtain ⟨z,load,loaded,hz,bank⟩ := fork.loadFaces_runs (ports rfl) hp
    have run := forward_round go (fork.route (inv:=true) ne bit (Banks.right_runs (a:=t.reg) load))
    let cost := 96 + classifyFee T H start (j.state.rows.get i free.real.2).p
    have step : forwardRound.Runs input (twin t z) (k+cost) (j.cap s) :=
      run.mono (by unfold cost;omega) le_rfl
    refine ⟨_,_,_,_,step,sweep_audit step,trace_frame bill rfl,
      .inverted free fork hit (hz.trans hp) loaded ?_ dec⟩
    unfold Wing.Found
    rw [bank];exact found

end DCH.Unified.Merger.TwoPhaseEngine.Refine
