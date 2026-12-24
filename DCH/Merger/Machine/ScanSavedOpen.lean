module

public import DCH.Merger.Machine.ScanSavedReads
import Mathlib.Tactic

/-! Preserve every token and its opening credit through the two boundary
searches of a reopened cell. The selected output tape is independent of
which router later reads the records. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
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

variable {p q : InitialEnd S T (discretize T G) G} {s : Slice (SiteInput S)}
  {bands : List (SiteBand S T G)} {z : Expenses}

theorem open_call_tape {u : PayloadInitial W p q s bands}
    (paid : OpenExpenses W u z) (rows : SliceRows p.point q.point s)
    (frame : CandidateFrame table p.point q.point s) :
    ∃kept,SavedTape table bands z.saved kept ∧
      ∀ {sta : EdgeTape (UpperChain S) EdgeLabels} {mov : EdgeTape D EdgeLabels}
      {value : End → PhaseRef} {route : Router} {base : ColumnArray (UpperChain S)},
      route.Fits sta mov value → ∀valid : ∀x,base.Valid x,
      ∀o : AlignedArray D p.point.1 q.point.1, route.lo≤p.point.1 → q.point.1≤route.hi →
      ∃ticks,OpenCallTape route sta mov base valid table p.point q.point s o (entryRef value p)
        (entryRef value q) bands (bands.map (packetBand value)) ticks kept ∧ ticks≤frontWork z+o.credit+13 := by
  induction paid with
  | collapsed eq =>
    refine ⟨[],⟨.nil,rfl⟩,?_⟩
    intro sta mov value route base fit valid o low high
    exact ⟨2,.empty eq,by unfold frontWork;omega⟩
  | refined run es log ord output =>
    refine ⟨_,run.savedTape table frame,?_⟩
    intro sta mov value route base fit valid o low high
    obtain ⟨time,work,limit⟩ := tree_run fit output ord rows frame (frame.aligned rows o.width base valid) o low high
    rw [List.map_map (g:=packetBand value),List.map_map (g:=(packetBand value ∘ SiteBand.ordinary))]
    change time≤_+o.credit+_+117*es.length+9 at limit
    exact ⟨time+4,.tree log rows frame o work,by dsimp only [frontWork];omega⟩
  | allLeft inner inv width no strict =>
    refine ⟨[],⟨.nil,rfl⟩,?_⟩
    intro sta mov value route base fit valid o low high
    obtain ⟨hit,charge,_⟩ := boundary_exact sta mov (frame.aligned rows o.width base valid) o false
    refine ⟨_,.miss o false rows frame rfl (hit.trans no),?_⟩
    rw [charge]
    simp only [frontWork,boundarySpec,InitialEnd.point,leftVisits,Bool.false_eq_true,↓reduceIte]
    omega
  | allRight inner inv width no strict =>
    refine ⟨[],⟨.nil,rfl⟩,?_⟩
    intro sta mov value route base fit valid o low high
    obtain ⟨hit,charge,_⟩ := boundary_exact sta mov (frame.aligned rows o.width base valid) o true
    refine ⟨_,.miss o true rows frame rfl (hit.trans no),?_⟩
    rw [charge]
    simp only [frontWork,boundarySpec,InitialEnd.point,rightVisits,↓reduceIte]
    omega
  | @prefixStep F z a q sl inner inv e found range strict rest paid ih =>
    have pos : e.point.1∈Set.Icc a.1 q.point.1 := ⟨range.1.le,range.2⟩
    obtain ⟨xs,saved,call⟩ := ih (rows.trimLow e.point pos.1) (frame.trimLow e.point pos.1)
    refine ⟨xs,saved,?_⟩
    intro sta mov value route base fit valid o low high
    have lo := low.trans pos.1
    have hi := pos.2.trans high
    have cut := o.cut_cost sorted pos
    obtain ⟨time,rec_,bound⟩ := call fit valid
      (o.split sorted _ pos).right lo high
    obtain ⟨hit,charge,identity⟩ := boundary_exact sta mov (frame.aligned rows o.width base valid) o false
    have event := hit.trans found
    have read_ := fit.found e ⟨lo,hi⟩ _ (identity _ found)
    refine ⟨_,.prefixHit o rows frame e pos ⟨event,by rw [event];exact read_⟩ rec_,?_⟩
    change time≤frontWork z+(o.split sorted _ pos).right.credit+13 at bound
    change _=leftVisits W a.1 q.point.1+7 at charge
    rw [charge]
    dsimp only at cut
    dsimp only [frontWork,Expenses.edge] at bound ⊢
    omega
  | @suffixStep F z b p sl inner inv e found range strict rest paid ih =>
    have pos : e.point.1∈Set.Icc p.point.1 b.1 := ⟨range.1,range.2.le⟩
    obtain ⟨xs,saved,call⟩ := ih (rows.trimHigh e.point pos.2) (frame.trimHigh e.point pos.2)
    refine ⟨xs,?_,?_⟩
    · simpa only [Nat.add_zero,List.append_nil,Expenses.edge] using
        saved.append (SavedTape.empty (F:=[.reversed (.equality e) (.cut b.1)]) rfl)
    intro sta mov value route base fit valid o low high
    have lo := low.trans pos.1
    have hi := pos.2.trans high
    have cut := o.cut_cost sorted pos
    obtain ⟨time,rec_,bound⟩ := call fit valid
      (o.split sorted _ pos).left low hi
    obtain ⟨hit,charge,identity⟩ := boundary_exact sta mov (frame.aligned rows o.width base valid) o true
    have event := hit.trans found
    have read_ := fit.found e ⟨lo,hi⟩ _ (identity _ found)
    rw [List.map_append]
    refine ⟨_,.suffixHit o rows frame e pos ⟨event,by rw [event];exact read_⟩ rec_,?_⟩
    change time≤frontWork z+(o.split sorted _ pos).left.credit+13 at bound
    change _=rightVisits W p.point.1 b.1+7 at charge
    rw [charge]
    dsimp only at cut
    dsimp only [frontWork,Expenses.edge] at bound ⊢
    omega

end DCH.Merger.Physical.PaperReplace.EqualityIndex
