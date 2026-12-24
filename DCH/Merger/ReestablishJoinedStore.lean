module

public import DCH.Merger.ReestablishJoinTrace
public import DCH.Merger.ReestablishOpenWindow
import Mathlib.Tactic

/-! Commit the joined site into the persistent reverse representation.
The extremal buffers, the first pivot and both subsequent payload runs
refer to the same handles. The event log includes the first pivot's two
ray shots and every later ray shot. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay TreeSplitter OracleArray
open scoped Classical
variable {S V T : Finset Point} {K : Finset Shortcut} {oldTable : CandidateTable V}
local notation "C" => PointCertificate T S K
local notation "D" => discretize S K
local notation "Old" => SiteEnd V S K
local notation "W" => sharpWindows T (discretize S K)

private theorem remembered {xs ys : List ℝ} {a : Closed ℝ xs} {b : Closed ℝ ys} (keys : xs=ys) (same : HEq a b) :
    joinedAnswerCredit (.pause a)=joinedAnswerCredit (.pause b) := by subst ys; cases same; rfl

structure JoinedLog (table : CandidateTable T) (p q : C) where
  ready : HeldSites table (.selected p) (.selected q)
  events : List (PhaseEvent T S K)
  work : ℕ
  kept : PhaseEvent.selections events⊆ready.origins
  ordered : EventList W (.selected p) (.selected q) events
  subdivision : Subdivision T S K p.origin.1 q.origin.1 events

theorem ResumedRepair.store {xs : List ℝ} {closed : SplitterJoin.Closed xs} {bank : ℕ} {p q : C} {read : ℝ→SiteInput T}
    {table : CandidateTable T} {full : Slice (SiteInput T)} (run : ResumedRepair (p:=p) (q:=q) (read:=read) closed bank table full)
    (sep : p.right.1<q.left.1) (model : RoofSite T S D K p.origin.1 q.origin.1)
    (rows : SliceRows p.origin q.origin full) (frame : CandidateFrame table p.origin q.origin full)
    (keys : xs=siteKeys T p.origin q.origin) :
    ∃ s : JoinedLog table p q,
      JoinTrace closed p q read table full s.ready s.work s.events ∧
      s.work+s.ready.energy≤bank+21*s.events.length ∧
      s.work+s.ready.energy+(s.events.map (PhaseEvent.work W)).sum ≤bank+1+37*s.events.length+
        2*closedColumns (UpperChain D) p.right.1 q.left.1+2*(UpperChain T).countP (fun z => decide (PhaseEvent.outsideRecord s.events z)) := by
  have words : full.items.map (fun v => v.p.1)=xs := by
    have eq := congrArg (List.map Prod.fst) rows.points
    rw [closedPart_keys] at eq
    simpa only [List.map_map,Function.comp_def] using eq.trans keys.symm
  obtain ⟨colors,ord,hm,bits,call⟩ := run
  let ask : JoinQuery closed p q read := ⟨colors,ord,hm,bits⟩
  let z := (closed.split colors hm).val
  suffices core : ∃ s : JoinedLog table p q, JoinTrace closed p q read table full s.ready s.work s.events ∧
      s.work+s.ready.energy≤bank+21*s.events.length by
    obtain ⟨s,ran,paid⟩ := core
    have rays := s.ordered.work_budget sharpWindows_tight (calls:=0) (by omega)
    change (s.events.map (PhaseEvent.work W)).sum+0≤2*closedColumns (UpperChain D) p.right.1 q.left.1+
      2*(UpperChain T).countP (fun z => decide (PhaseEvent.outsideRecord s.events z))+16*s.events.length+1 at rays
    exact ⟨s,ran,paid,by omega⟩
  dsimp only at call
  cases said : ((Closed.joined closed).query ord colors hm).val with
  | pause later =>
    rw [said] at call
    obtain ⟨s,cols,eq,paid⟩ := call
    let held : HeldCell table (.selected p) (.selected q) := .joined p q read s sep full rows frame (cols.trans words.symm)
    let log : JoinedLog table p q := ⟨.step held (.done _),[],z.inspections+z.transfers,by simp [PhaseEvent.selections],⟨by simp,by simp,by simp,by simp,by simp⟩,.stop ..⟩
    refine ⟨log,.pause ask later said s cols eq sep rows frame (cols.trans words.symm),?_⟩
    change z.inspections+z.transfers+(joinedAnswerCredit (.pause s.splitter)+4*full.size+4+0)≤bank+21*0
    change z.inspections+z.transfers+joinedAnswerCredit (.pause later)+4*full.size+4≤bank at paid
    rw [remembered cols eq]; omega
  | split l x r =>
    rw [said] at call
    obtain ⟨v,i,inside,left,right,org,sepL,sepR,idx,lenL,lenR,paid⟩ := call
    obtain ⟨head,first_,hbank,hsel⟩ := left.keep
    obtain ⟨tail,second_,tbank,tsel⟩ := right.keep
    have before := p.origin_mem.2.trans_lt (sepL.trans_le v.origin_mem.1)
    have after_ := v.origin_mem.2.trans_lt (sepR.trans_le q.origin_mem.1)
    let e : PhaseEvent T S K := .selected p.origin.1 q.origin.1 (read x) v
    have lsep : (SiteEnd.selected p).Ordered (.selected v) := ⟨before,sepL⟩
    have rsep : (SiteEnd.selected v).Ordered (.selected q) := ⟨after_,sepR⟩
    have shot := shoot_pivot W (read x) v org lsep rsep model
    have loc : (read x).p.1∈Ioo p.origin.1 q.origin.1 := org ▸ (And.intro before after_)
    have ordered := adjacentEvents e left.geometry right.geometry ⟨org,shot.1,shot.2.1,Ioo_subset_Icc_self loc⟩ rfl rfl
      (congrArg Prod.fst org).le (congrArg Prod.fst org).symm.le loc ⟨sepL.le,sepR.le⟩
    have keep := Produced.select (a:=read x) (p:=.selected p) (q:=.selected q) v left.produced.toProduced right.produced.toProduced
      ((left.run.endpoint_names before).2 (List.mem_singleton_self v))
    have stored : PhaseEvent.selections (left.events++e::right.events)⊆(head.append tail).origins := by
      rw [HeldSites.append_origins,hsel,tsel]
      simpa only [storedOrigins,List.flatMap_append,List.map_append,List.toFinset_append,e,SiteEnd.point] using keep.kept
    let log : JoinedLog table p q := ⟨head.append tail,left.events++e::right.events,z.inspections+z.transfers+left.work+right.work,stored,ordered,
      .selected _ _ _ _ org loc left.subdivision right.subdivision⟩
    refine ⟨log,.split ask l x r said v i inside org idx lenL lenR sepL sepR left right head tail first_ second_,?_⟩
    change z.inspections+z.transfers+left.work+right.work+(head.append tail).energy ≤ bank+21*(left.events++e::right.events).length
    change z.inspections+z.transfers+left.work+right.work+(left.bands.map StoredBand.credit).sum+(right.bands.map StoredBand.credit).sum≤bank+21*(left.events.length+right.events.length) at paid
    rw [HeldSites.append_energy,hbank,tbank,List.length_append,List.length_cons]
    omega

theorem JoinedRepair.store {a b c d : Old} {L : Archived oldTable a b} {R : Archived oldTable c d}
    {lo : OpenBoundary L} {hi : OpenBoundary R} {fresh : List ℝ} {p q : C} {read : ℝ→SiteInput T}
    {table : CandidateTable T} {full : Slice (SiteInput T)} (run : JoinedRepair (p:=p) (q:=q) (read:=read) lo hi fresh table full)
    (sep : p.right.1<q.left.1) (model : RoofSite T S D K p.origin.1 q.origin.1)
    (rows : SliceRows p.origin q.origin full) (frame : CandidateFrame table p.origin q.origin full)
    (keys : lo.block.items++fresh++hi.block.items=siteKeys T p.origin q.origin) :
    ∃ s : JoinedLog table p q,
      JoinTrace (SplitterJoin.join lo.block.ends hi.block.ends fresh) p q read table full s.ready s.work s.events ∧
      s.work+s.ready.energy≤sliceCredit L.saved.rows+sliceCredit R.saved.rows+10*fresh.length+12+21*s.events.length ∧
      s.work+s.ready.energy+(s.events.map (PhaseEvent.work W)).sum ≤
        sliceCredit L.saved.rows+sliceCredit R.saved.rows+10*fresh.length+13+37*s.events.length+
        2*closedColumns (UpperChain D) p.right.1 q.left.1+2*(UpperChain T).countP (fun z => decide (PhaseEvent.outsideRecord s.events z)) := by
  exact ResumedRepair.store run sep model rows frame keys

end DCH.Merger
