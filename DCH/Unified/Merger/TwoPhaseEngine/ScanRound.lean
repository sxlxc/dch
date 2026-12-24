module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanOutcome
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

variable {bottom : Word} {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}

open GuardWindowBridge Schedule

/-- Probe the worklist head. An inversion executes both outward scans
then trims the overlapping splitter trees and pushes the reversed band. -/
theorem scanRound_runs (src : Source x sd τ s j w g n)
    (layout : Layout base s (j::js) done bottom)
    (q : PayloadQuery j.state j.a j.d) (W : EdgeWindows S (discretize T H))
    (model : RoofSite S T (discretize T H) H j.a.point.1 j.d.point.1)
    (sight : j.z.inner ≠ [] → Sight j τ g h loc start)
    (windows : ∀ {t i l r c}, Fork s t j w g n i l r →
      ∀ free : q.colors.Uncolored (i+1), Fits j c i free.real.2 →
        NormalWindow x sd τ loc c t.heap l r)
    (access : Contact.Input x sd h τ S T H loc) (sub : j.z.inner ⊆ x.lane sd)
    (events : List Event) (log : Contact.Log base events) (head : saved s (Emit.source 3) = headE events)
    (lanes : ∀ d, SpineFront.LaneRows h d (x.lane d)) (inside : Seed.Contains h base)
    (localCuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T))
    (search : Bool → Update.Query)
    (len : j.z.keys.length = j.z.inner.length) (scratch extra : Contact.Bank) :
    let input := Banks.store s.reg scratch s.heap
    ∃ out k cost after_ more pending later, scanRound.Runs (input.extend extra) out (k+cost) (j.cap s+9) ∧
      SweepAudit scanRound (input.extend extra) out (k+cost) (j.cap s+9) ∧
      TreeBill.Trace (reserve (j::js) done) after_ [(k,opFee)] ∧
      ScanOutcome x sd τ base h s j js done w g n q W loc start events bottom extra out after_ cost more pending later := by
  intro input
  obtain ⟨t,y,k,fee,sites,go,_,bill,ans⟩ := forwardProbe_runs src q W model sight scratch
  change forwardProbe.Runs input (twin t y) _ _ at go
  rcases ans with ⟨z,stop,rfl,park,eq,rfl,rfl⟩|
    ⟨i,l,r,free,e,f,ls,rs,mid,count,rfl,fork,ne,kids,rfl,_,pl,pr,bit,ports,hp,_,found,dec⟩
  · have run := scan_round go (scan_park (extra:=extra) eq)
    refine ⟨_,k,68,_,_,_,_,run.mono (by omega) le_rfl,?_,trace_frame bill ?_,
      .paused stop park (layout.pause park) (.paused stop src.ord src.rows)⟩
    · exact sweep_audit (run.mono (by omega) le_rfl)
    simp [reserve,archiveReserve];omega
  cases kids with
  | selected c org left right =>
    have fits : Fits j c i free.real.2 := ⟨org,left,right⟩
    have same : y.heap = t.heap := hp
    have nz : j.z.inner ≠ [] := by obtain ⟨_,m,_⟩ := found;exact List.ne_nil_of_mem m
    obtain ⟨a,b,u,v,push,after_,bank,hi,lo,rl,rr,effect⟩ := fork.pushNormal_runs src layout free fits
      (sight nz).path same pl pr (by
        obtain ⟨z,m,eq,h,_⟩ := found;exact ⟨z,m,eq,h⟩) access.other.pin (windows fork free fits)
    have size : y.size = t.size := congrArg (fun h : Heap => h.keys.card) same
    rw [←size] at push
    have run := scan_round go (fork.scan_route (inv:=false) ne bit ((pushNormal.bank_runs extra push).mono
      le_rfl (Nat.le_add_right ..)))
    let cost := 87 + classifyFee T H start c.origin + normalCost c
    have step : scanRound.Runs (input.extend extra) ((Banks.store a.reg b a.heap).extend extra) (k+cost) (j.cap s+9) :=
      run.mono (by unfold cost;rw [org];omega) le_rfl
    have fixed : Fixed s a := by
      obtain ⟨_,pop,held,_⟩ := fork
      intro m hm
      rw [bank,held,pop,Phase.ready_fixed _ _ _ hm]
    refine ⟨_,_,_,_,_,_,_,step,sweep_audit step,trace_frame bill ?_,
      .selected free fits after_ effect fixed hi lo dec⟩
    simp only [reserve,archiveReserve,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      eastJob,westJob,rl,rr]
    omega
  | inverted e f hit =>
    obtain ⟨z,load,_,hz,bank⟩ := fork.loadFaces_runs (ports rfl) hp
    obtain ⟨u,mu,eq,found,ptr⟩ := found
    have inc : Seed.Contains h z.heap := by
      rw [hz,hp]
      exact fork.flagged_contains (sight (List.ne_nil_of_mem mu)).sub
    have br : Wing.Found true T ∅ τ loc u z := by unfold Wing.Found;rw [bank];exact found
    have atPivot := hit
    rw [←eq] at atPivot
    obtain ⟨a,b,find,_,ha,hb,west,east⟩ := Contact.pair_runs access model atPivot (sub mu)
      br ((congrFun bank _).trans ptr) inc extra
    rw [eq] at find
    have cuts := fork.cuts src access.lane sub len free hit west east
    obtain ⟨v,m,_,_,cut,_,deleted,paid⟩ := deleteBoth_runs fork layout (hb.trans (hz.trans hp)) cuts
    obtain ⟨frame,sv⟩ := deleted.preserve fork layout (hb.trans (hz.trans hp))
    obtain ⟨_,out,_,_,emit,_,first,second,_,_,incl⟩ :=
      submitBoth_runs v search (log.mono frame) (sv.trans head) lanes
        (fun _ _ rd => frame _ _ (inside _ _ rd)) west east
    have width := (hit.left.2.trans hit.right.1).le
    obtain ⟨end_,_,_,_,install,_,wr,wl,pl,pr,head',cur,fixed,_⟩ :=
      finishInverted_runs fork layout (hb.trans (hz.trans hp)) deleted first second inside access
        localCuts model ⟨hit.left.1,width.trans hit.right.2⟩ ⟨hit.left.1.trans width,hit.right.2⟩
    obtain ⟨keep,log'⟩ := after_install fork layout (hb.trans (hz.trans hp)) deleted
      first second log wr wl
    obtain ⟨_,_,ta,tb,one,two⟩ := invertedTickets fork layout (hb.trans (hz.trans hp)) deleted
      first second wr wl log' (fun _ _ rd => keep _ _ (inside _ _ rd)) access
    obtain ⟨last,push,_,batch⟩ := Contact.addBatch_runs log' head' ta tb one two
    have run := scan_round go (fork.scan_route (inv:=true) ne bit
      (scanBatch_runs (scanIssue_runs (scanTrim_runs (scanInverted_runs load find) cut) emit install) push))
    let p := (j.state.rows.get i free.real.2).p
    let cost := 432 + classifyFee T H start p + Contact.cost e f p
    have step : scanRound.Runs (input.extend extra) (held last a b) (k+m+cost) (j.cap s+9) :=
      run.mono (by unfold cost p;omega) le_rfl
    exact ⟨_,_,_,_,_,_,_,step,sweep_audit step,trace_frame (charge_delete (j:=j) bill paid) rfl,
      .inverted free fork hit (hb.trans (hz.trans hp)) (ha.trans hb.symm) west east deleted
        first second wr wl pl pr keep log' head' incl fixed (batch.cursor.trans cur) batch
        (deleted.worklist fork layout (hb.trans (hz.trans hp)) incl wr wl pl pr batch) dec⟩

end DCH.Unified.Merger.TwoPhaseEngine.Refine
