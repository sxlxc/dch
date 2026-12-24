module

public import DCH.Merger.Machine.ScanPivotInspect
import Mathlib.Tactic

/-! The same splitter, column subdivisions and timed edge inspections drive both forms of publication. A terminating probe supplies the reference used by the selected branch. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open Overlay OracleArray Cslib.Algorithms.Lean
open scoped Classical

variable {S T V : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "U" => discretize T G
local notation "W" => sharpWindows S (discretize T G)
local notation "End" => SiteEnd S T G
local notation "EqEnd" => EdgeEquality S T G
local notation "Event" => PhaseEvent S T G
local notation "Input" => SiteInput S
local notation "Reply" => ScanReply EdgeLabels EdgeLabels
variable {sta : EdgeTape (UpperChain S) EdgeLabels}
  {mov : EdgeTape (UpperChain (discretize T G)) EdgeLabels}
  {value : SiteEnd S T G → PhaseRef}

local notation "IE" => InitialEnd S T (discretize T G) G
local notation "D" => UpperChain (discretize T G)
local notation "sorted" => upperChain_increasing (discretize T G)
variable {route : Router} {base : ColumnArray (UpperChain S)} {validBase : ∀x,base.Valid x}
local notation "fits_" => Router.Fits route sta mov value



variable {p q : SiteEnd S T G} {s : PayloadState S} {es : List (PhaseEvent S T G)}
  {log : RecordedEvents (sharpWindows S (discretize T G)) p q s es} {left right : PhaseRef}
  {rs : List (ScanReply EdgeLabels EdgeLabels)} {out : List SourcePacket} {time : ℕ}

theorem deliver_of_emit (sent : emit route log left right rs out time) :
    deliver route log left right rs out time := by
  induction log generalizing left right rs out time with
  | stop => exact sent
  | selected a _ _ _ _ _ _ l r =>
    obtain ⟨v,x,y,chosen,fst,snd,m,n,answers,hit,front,back,both,clock⟩ := sent
    exact ⟨v,x,y,chosen,fst,snd,m,n,answers,hit.index a,l front,r back,both,clock⟩
  | inverted _ _ _ _ _ _ l r =>
    obtain ⟨v,x,y,lo,hi,fst,snd,m,n,answers,one,two,front,back,both,clock⟩ := sent
    exact ⟨v,x,y,lo,hi,fst,snd,m,n,answers,one,two,l front,r back,both,clock⟩

theorem emit_cost (sent : emit route log left right rs out time) :
    time=48*es.length+8 ∧ rs.length=es.length := by
  induction log generalizing left right rs out time with
  | stop =>
    obtain ⟨rfl,_,rfl⟩ := sent
    exact ⟨rfl,rfl⟩
  | selected _ _ _ _ _ _ _ l r =>
    obtain ⟨_,_,_,_,_,_,_,_,rfl,_,front,back,_,rfl⟩ := sent
    obtain ⟨rfl,one⟩ := l front
    obtain ⟨rfl,two⟩ := r back
    simp only [List.length_append,List.length_cons,one,two]
    exact ⟨by omega,trivial⟩
  | inverted _ _ _ _ _ _ l r =>
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl,_,_,front,back,_,rfl⟩ := sent
    obtain ⟨rfl,one⟩ := l front
    obtain ⟨rfl,two⟩ := r back
    simp only [List.length_append,List.length_cons,one,two]
    exact ⟨by omega,trivial⟩

def Tree (route : Router) (sta : EdgeTape (UpperChain S) EdgeLabels)
    (mov : EdgeTape D EdgeLabels)
    (log : RecordedEvents W p q s es) (rows : SliceRows p.point q.point s.rows)
    (frame : CandidateFrame table p.point q.point s.rows)
    (inner : AlignedArray (UpperChain S) p.point.1 q.point.1)
    (outer : AlignedArray D p.point.1 q.point.1)
    (left right : PhaseRef) (bands : List (StoredBand S T G)) (out : List SourcePacket)
    (time : ℕ) : Prop :=
  ∃split views rank credit,
    log.Output bands split ∧
    ArraySubdivision (upperChain_increasing U) outer es views rank credit ∧
    let direct := log.direct table rows frame inner
    let answers := inspectLog sta mov es (direct.emit []) views
    emit route log left right answers.ret out (48*es.length+8) ∧
    time=split+direct.work+rank+answers.time+(48*es.length+8)

variable {rows : SliceRows p.point q.point s.rows}
  {frame : CandidateFrame table p.point q.point s.rows}
  {inner : AlignedArray (UpperChain S) p.point.1 q.point.1}
  {outer : AlignedArray (UpperChain (discretize T G)) p.point.1 q.point.1}
  {bands : List (StoredBand S T G)}

theorem tree_iff :
    treeRun route sta mov log rows frame inner outer left right bands out time ↔
      Tree route sta mov log rows frame inner outer left right bands out time := by
  constructor
  · rintro ⟨split,views,rank,credit,send,plan,layout,fired,fee⟩
    have retained := emit_of_deliver fired
    obtain rfl := (emit_cost retained).1
    exact ⟨split,views,rank,credit,plan,layout,retained,fee⟩
  · rintro ⟨split,views,rank,credit,plan,layout,fired,fee⟩
    exact ⟨split,views,rank,credit,_,plan,layout,deliver_of_emit fired,fee⟩

theorem Tree.paid (run : Tree route sta mov log rows frame inner outer left right bands out time)
    (valid : EventList W p q es) :
    ∃split,log.Output bands split ∧
      time≤split+outer.credit+(es.map (PhaseEvent.work W)).sum+117*es.length+9 := by
  obtain ⟨split,views,rank,credit,plan,layout,_,fee⟩ := run
  let direct := log.direct table rows frame inner
  have i := direct.cost
  have o := layout.cost
  have checked := (inspectLog_exact sta mov direct.fits layout.each valid.realized).2
  exact ⟨split,plan,by dsimp only [direct] at i checked; omega⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
