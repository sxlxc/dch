module
public import DCH.Unified.Merger.TwoPhaseEngine.SecondEnds
public import DCH.Unified.Merger.TwoPhaseEngine.Coalesce
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical


open Set TaggedLane ColumnRay Fusion
namespace Second
variable {S T : Finset Point} {H : Finset Shortcut} {tab : CandidateTable T}
    {block : HeldSegment S H tab} {τ : Params} {z : SiteData} {side : Bool}
    {x : Data} {f : Heap} {lane : List Loc}

open FingerTree24Mut
variable {s : State} {j : PointerBridgeSearch.Links} {I : Inputs} {K : Finset Point}
  {b : Bool} {zs : List SiteData}

def NodeRows (x : Data) (h : Heap) (b : Bool) :=
  ∀ v ∈ x.lane b, ∃ row, h.lookup v.addr = some row ∧ row 5 = .ptr v.node

def loadBand : Splitter.Micro := .seqList [
  .read 1 2 31,.read 31 4 31,.read 31 5 31,
  .read 1 3 30,.read 30 4 30,.read 30 5 30,.read 30 4 30]

def readBand := embed (loadBand.toRoutine 27)

theorem readBandNodes_runs (work : Worklist s.heap (z::zs)) (cur : (low s).reg 1 = .ptr z.addr)
    (live : NodeRows x s.heap b) (path : Tagged s.heap (x.lane b) j)
    (chain : (x.lane b).map (Loc.eval τ) = UpperChain T) (model : CandidateModels side τ block z)
    (lo : z.lo.vertex ∈ x.lane b) (hi : z.hi.vertex ∈ x.lane b) :
    ∃ t, readBand.Runs s t 13 s.size ∧ t.heap = s.heap ∧
      (low t).reg 31 = after (beyond τ (x.lane b) block.a.point.1) ∧
      (low t).reg 30 = after (beyond τ (x.lane b) block.b.point.1) := by
  obtain ⟨⟨p,q,l,r,a,d,site,left,right⟩,_⟩ := work
  obtain ⟨u,first,ln⟩ := live _ lo
  obtain ⟨v,last,rn⟩ := live _ hi
  obtain ⟨start,pre,post,eq,stop⟩ := bounds chain model lo hi
  obtain ⟨_,_,_,_,tag⟩ := TaggedLane.read path eq
  let w := ((low s).put 31 (.ptr z.lo.vertex.node)).put 30 (after post)
  have hp : (low s).heap = s.heap := rfl
  have ev : loadBand.exec (low s) = some w := by
    simp +decide [loadBand,Step.seqList,Step.exec,Store.put,w,cur,hp,site,left,right,first,
      last,ln,rn,tag,siteRow,boundRow,searchRow]
  obtain ⟨t,run,out,_⟩ := embed_runs (s:=s) (Step.sound _ 27 ev).1
  have he : t.heap = s.heap := congrArg (fun m : Splitter.Mem => m.heap) out
  refine ⟨t,run,he,?_⟩
  rw [out,start,stop]
  simp +decide [w,Store.put]

def openBand := Routine.seq (port 27) readBand TaggedBuild.buildPadded

theorem openBandNodes_runs (work : Worklist s.heap (z::zs)) (cur : (low s).reg 1 = .ptr z.addr)
    (live : NodeRows x s.heap b) (path : Tagged s.heap (x.lane b) j)
    (chain : (x.lane b).map (Loc.eval τ) = UpperChain T) (model : CandidateModels side τ block z)
    (lo : z.lo.vertex ∈ x.lane b) (hi : z.hi.vertex ∈ x.lane b)
    (legal : I.Legal) (src : (x.lane b).map Loc.point = source I K b) :
    let n := openColumns (UpperChain T) block.a.point.1 block.b.point.1
    ∃ pre vs post y o q k, x.lane b = pre ++ vs ++ post ∧ vs.length = n ∧
      vs.map (Loc.eval τ) = z.inner.map (Loc.eval τ) ∧
      openBand.Runs s y k (s.size + C_col_space*(1+n)) ∧
      Split y.heap o s.heap ∧ Padded y vs q o ∧
      k + reserve n q ≤ 14 + TaggedBuild.rate*(1+n) := by
  intro n
  obtain ⟨pre,vs,post,eq,first,last,view,len⟩ := interval chain block
  obtain ⟨t,rd,hp,ptr,stop⟩ := readBandNodes_runs work cur live path chain model lo hi
  rw [←first] at ptr
  rw [←last] at stop
  obtain ⟨y,o,q,k,build,_,split,tree,bill⟩ :=
    TaggedBuild.buildPadded_runs (t:=t) legal src (hp.symm ▸ path) eq ptr stop
  have same : vs.map (Loc.eval τ) = z.inner.map (Loc.eval τ) := by
    rw [view,model.2.2.1,closedPart]
    apply List.filter_congr
    intro u m
    have hm := mem_upperChain.mp m
    exact decide_eq_decide.mpr ⟨fun h => ⟨h.1.le,h.2.le⟩,fun h =>
      ⟨lt_of_le_of_ne h.1 (block.a.no_vertex hm).symm,lt_of_le_of_ne h.2 (block.b.no_vertex hm)⟩⟩
  rw [show vs.length = n from len] at build bill
  exact ⟨_,_,_,_,_,_,_,eq,len,same,(Routine.seq_runs (port 27) rd build).mono le_rfl
    (by simp [Store.size,hp]),hp ▸ split,tree,by omega⟩

theorem readBand_runs (work : Worklist s.heap (z::zs)) (cur : (low s).reg 1 = .ptr z.addr)
    (live : Direct.Live x s.heap b) (path : Tagged s.heap (x.lane b) j)
    (chain : (x.lane b).map (Loc.eval τ) = UpperChain T) (model : CandidateModels side τ block z)
    (lo : z.lo.vertex ∈ x.lane b) (hi : z.hi.vertex ∈ x.lane b) :
    ∃ t, readBand.Runs s t 13 s.size ∧ t.heap = s.heap ∧
      (low t).reg 31 = after (beyond τ (x.lane b) block.a.point.1) ∧
      (low t).reg 30 = after (beyond τ (x.lane b) block.b.point.1) :=
  readBandNodes_runs work cur (fun _ m => node live m) path chain model lo hi

theorem openBand_runs (work : Worklist s.heap (z::zs)) (cur : (low s).reg 1 = .ptr z.addr)
    (live : Direct.Live x s.heap b) (path : Tagged s.heap (x.lane b) j)
    (chain : (x.lane b).map (Loc.eval τ) = UpperChain T) (model : CandidateModels side τ block z)
    (lo : z.lo.vertex ∈ x.lane b) (hi : z.hi.vertex ∈ x.lane b)
    (legal : I.Legal) (src : (x.lane b).map Loc.point = source I K b) :
    let n := openColumns (UpperChain T) block.a.point.1 block.b.point.1
    ∃ pre vs post y o q k, x.lane b = pre ++ vs ++ post ∧ vs.length = n ∧
      vs.map (Loc.eval τ) = z.inner.map (Loc.eval τ) ∧
      openBand.Runs s y k (s.size + C_col_space*(1+n)) ∧
      Split y.heap o s.heap ∧ Padded y vs q o ∧
      k + reserve n q ≤ 14 + TaggedBuild.rate*(1+n) :=
  openBandNodes_runs work cur (fun _ m => node live m) path chain model lo hi legal src

end Second

end DCH.Unified.Merger.TwoPhaseEngine
