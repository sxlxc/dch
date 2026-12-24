module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Outcome
import Mathlib.Tactic

/-! Each round is charged against its span, passing two disjoint sets
of untested interior vertices on to its children. -/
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


variable {z : Aux} {u v : Triple} {k m limit : ℕ} {extra : Contact.Bank}


variable {bottom : Word}
set_option maxHeartbeats 1400000

theorem round_runs (src : Source x sd τ s j w g n)
    (layout : Layout base s (j::js) [] bottom)
    (q : PayloadQuery j.state j.a j.d) (W : EdgeWindows S (discretize T H))
    (model : RoofSite S T (discretize T H) H j.a.point.1 j.d.point.1)
    (sight : j.z.inner ≠ [] → Sight j τ g h loc start)
    (data : Ribbon.Scanner x sd τ h S T H loc) (path : Ribbon.Locator x (!sd) τ loc)
    (ready : Refine.Pending x sd τ j)
    (events : List Event) (log : Contact.Log base events) (head : saved s (Emit.source 3) = headE events)
    (lanes : ∀ d, SpineFront.LaneRows h d (x.lane d)) (inside : Seed.Contains h base)
    (localCuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T))
    (search : Bool → Update.Query)
    (len : j.z.keys.length = j.z.inner.length) (scratch extra : Contact.Bank) :
    ∀ (_ : Index x (!sd) h τ vs xs o) (_ : Seed.Contains o base)
      (_ : d.Holds τ vs j.a.point.1 j.d.point.1) (_ : Leads z xs d),
    ∃ out k cost after_ more pending later move work,
      round.Runs ((packScan s scratch extra).extend z)
        ((Decode.finish out pending later events).extend (record z xs move)) work (j.cap s+9) ∧
      TreeBill.Trace (Refine.reserve (j::js) []) after_ [(k,opFee)] ∧
      Outcome x sd τ base h s j js [] w g n q W loc events bottom extra out after_ cost more pending later ∧
      Support τ vs d move js more ∧ work + potential (move.children d) ≤ k + cost + d.pay + turnFee := by
  intro idx inc hold lead
  have sub := ready.lane.subset
  have access := data.contact
  obtain ⟨t,y,k,fee,sites,go,_,bill,ans⟩ := probe_runs src q W model sight (seed scratch z)
    idx data path layout inc hold (seed_at lead _ _)
  change probe.Runs _ (twin t y) _ _ at go
  rcases ans with ⟨cell,stop,rfl,park,eq,rfl,rfl⟩|
    ⟨i,l,r,free,e,f,ls,rs,mid,count,pivot,rfl,fork,ne,kids,rfl,_,pl,pr,bit,ports,hp,div,split,raw,clear,dec,ori⟩
  · have run := round_of go (route_park (extra:=extra) (xs:=xs) eq)
    refine ⟨packScan t (seed scratch z) extra,k,68,_,_,_,_,.pause,3+1+(k+66+0+1+2),?_,trace_frame bill ?_,
      .paused stop park (layout.pause park) (.paused stop src.ord src.rows),
      ⟨[],rfl,.nil⟩,?_⟩
    · simp only [Decode.finish,List.cons_ne_nil,false_and,ite_false];exact run
    · simp [Refine.reserve,archiveReserve];omega
    simp [Move.children,potential,turnFee];omega
  have pay := fun inv => Move.pay (inv:=inv) split.1 split.2.1
  cases kids with
  | selected c org left right =>
    have fits : Fits j c i free.real.2 := ⟨org,left,right⟩
    have same : y.heap = t.heap := hp
    have clear := clear rfl
    rw [←org] at clear
    obtain ⟨a,b,u,v,push,after_,bank,hi,lo,rl,rr,⟨_,wy,wz⟩,effect⟩ := pushClear_runs fork src layout free fits
      same pl pr clear data path inside ready
    have size : y.size = t.size := congrArg (fun h : Heap => h.keys.card) same
    rw [←size] at push
    have both : pushMarked.Runs (triple t y extra) (Decode.stamp (packScan a b extra))
        (normalCost c + 10 + 1 + 5) (y.size+9) := by
      have sz : a.size ≤ y.size := push.output_size
      exact (Routine.seq_runs _ (pushClear.bank_runs extra push) (Decode.label_runs a b extra)).mono
        le_rfl (by omega)
    have run := round_of go (route_branch (inv:=false) fork ne bit div both)
    have fixed : Fixed s a := by
      obtain ⟨_,pop,held,_⟩ := fork
      intro m hm
      rw [bank,held,pop,Phase.ready_fixed _ _ _ hm]
    refine ⟨packScan a b extra,_,_,_,_,_,_,.split false pivot,
      3+1+(k+66+(3+(d.cost pivot + detectFee))+1+(5+1+(normalCost c+10+1+5)+2)),?_,trace_frame bill ?_,
      .selected free fits after_ effect fixed (fork.here ori wy wz) hi lo dec,?_,?_⟩
    · rw [Decode.finish,ite_eq_left (by simp)];exact run
    · simp only [Refine.reserve,archiveReserve,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        eastJob,westJob,rl,rr]
      omega
    · obtain ⟨left',right'⟩ := split.2.2 c.origin.1 c.origin.1 (le_of_eq (congrArg Prod.fst org))
        (ge_of_eq (congrArg Prod.fst org))
      exact ⟨[_,_],rfl,.cons right' (.cons left' .nil)⟩
    have := pay false
    unfold turnFee;omega
  | inverted e f hit =>
    obtain ⟨z,load,_,hz,bank⟩ := fork.loadFaces_runs (ports rfl) hp
    obtain ⟨u,mu,eq,found,ptr⟩ := raw rfl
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
    obtain ⟨end_,_,_,_,install,_,wr,wl,pl,pr,head',cur,fixed,lives⟩ :=
      finishInverted_runs fork layout (hb.trans (hz.trans hp)) deleted first second inside access
        localCuts model ⟨hit.left.1,width.trans hit.right.2⟩ ⟨hit.left.1.trans width,hit.right.2⟩
    obtain ⟨keep,log'⟩ := after_install fork layout (hb.trans (hz.trans hp)) deleted
      first second log wr wl
    obtain ⟨_,_,ta,tb,one,two⟩ := invertedTickets fork layout (hb.trans (hz.trans hp)) deleted
      first second wr wl log' (fun _ _ rd => keep _ _ (inside _ _ rd)) access
    obtain ⟨last,push,_,batch⟩ := Contact.addBatch_runs log' head' ta tb one two
    have run := round_of go (route_branch (inv:=true) fork ne bit div
      (scanBatch_runs (scanIssue_runs (scanTrim_runs (scanInverted_runs load find) cut) emit install) push))
    refine ⟨held last a b,_,_,_,_,_,_,.split true pivot,
      k+m+432+Contact.cost e f (j.state.rows.get i free.real.2).p + d.cost pivot + detectFee + 60,?_,trace_frame (charge_delete (j:=j) bill paid) rfl,
      .inverted free fork hit (hb.trans (hz.trans hp)) (ha.trans hb.symm) west east deleted
        first second wr wl pl pr lives keep log' head' incl fixed (batch.cursor.trans cur) batch
        (deleted.worklist fork layout (hb.trans (hz.trans hp)) incl wr wl pl pr batch) dec,?_,?_⟩
    · rw [Decode.finish,ite_eq_right (fun h => by have e := congrArg List.length h.2;simp at e;omega)]
      exact run.mono (by omega) le_rfl
    · obtain ⟨left',right'⟩ := split.2.2 e.point.1 f.point.1 hit.left.2.le hit.right.1.le
      exact ⟨[_,_],rfl,.cons left' (.cons right' .nil)⟩
    have := pay true
    unfold turnFee;omega

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward
