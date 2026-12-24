module

public import DCH.Merger.Machine.ScanPivotJoinMarks
import Mathlib.Tactic

/-! Both resumed and reopened cells use the cached tape. A reopened stored query has a missing guard and therefore must return the same pivot as the original cut. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


namespace Schedule
open EqualityIndex Publish
open Cslib.Algorithms.Lean
variable {S T V : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "U" => discretize T G
local notation "W" => sharpWindows S (discretize T G)
local notation "End" => SiteEnd S T G
local notation "EqEnd" => EdgeEquality S T G
local notation "Event" => PhaseEvent S T G
local notation "Input" => SiteInput S
local notation "Old" => SiteEnd S V G
local notation "IE" => InitialEnd S T (discretize T G) G
local notation "D" => UpperChain (discretize T G)
local notation "sorted" => upperChain_increasing (discretize T G)
variable {sta : EdgeTape (UpperChain S) EdgeLabels}
  {mov : EdgeTape (UpperChain (discretize T G)) EdgeLabels}
  {route : Router} {base : ColumnArray (UpperChain S)} {validBase : ∀x,base.Valid x}
  {heap : Storage} {loc : Point → ℕ} {layout_ : List ℕ}
  {arr : ColumnArray (UpperChain (discretize T G))}
  {l r : Option PhaseRef} {bs : List (SiteBand S T G)} {ps : List SourcePacket}
  {time before after work : ℕ} {kept : List SearchSlot} {i : Mark} {marks : List Mark}


variable {p q : PointCertificate S V G} {s : PayloadState S}
  {a : Former p T (discretize T G) G} {b : Former q T (discretize T G) G}
  {c d : PointCertificate S T G}
  {events : List (PhaseEvent S T G)} {bands : List (StoredBand S T G)}
  {log : RecordedEvents (sharpWindows S (discretize T G)) (.selected c) (.selected d) s events}

def Pending (s : PayloadState S) : Mark → ℕ → Prop
  | none,n => n=0
  | some u,n => Prepared s u.a u.b u.opening ∧ n=available s u.a u.b u.opening

theorem pending {a b : Point} {x y : Signal}
    (h : Fit (a,b,numericToken s,x,y) i before) : Pending s i before := by
  cases h with
  | idle => rfl
  | @due _ _ _ _ u _ _ ready =>
    cases u with
    | mk a b start => cases start <;> exact ⟨ready,rfl⟩

def Checked (heap : Storage) (loc : Point → ℕ) (layout_ : List ℕ)
    (log : RecordedEvents W (.selected c) (.selected d) s events) (bands : List (StoredBand S T G))
    (split : ℕ) : Mark → ℕ → ℕ → Prop
  | none,k,t => k=0 ∧ t=0
  | some u,k,t =>
    let xs := segmentOf layout_ s.rows
    let cache := mount xs u.a u.b u.opening (numericToken s)
    Visit heap loc xs cache u.a u.b log bands split k t

def Cut (heap : Storage) (loc : Point → ℕ) (layout_ : List ℕ) (op : StoredOpening a b s) :
    Mark → ℕ → Prop
  | none,k => k=0
  | some u,k =>
    let xs := segmentOf layout_ s.rows
    let cache := Driver.encode (mount xs u.a u.b u.opening (numericToken s))
    ∃i z,Driver.Execute heap a.red b.blue (.found (.cell z)) i cache ∧
      decode heap z=some (CandidateWindow.view (s.rows.get op.i op.bound)) ∧
      FingerTree.Code.read heap z 2=some (.ptr (loc (s.rows.get op.i op.bound).p)) ∧
      i+64≤32*k

theorem checked (win : Window heap loc s.rows (segmentOf layout_ s.rows))
    (ready : Pending s i before) (events_ : log.Output bands time) :
    ∃k u,Checked heap loc layout_ log bands time i k u ∧ k+u≤before+80*time := by
  cases i with
  | none => exact ⟨0,0,⟨rfl,rfl⟩,by omega⟩
  | some m =>
    obtain ⟨ok,rfl⟩ := ready
    exact visit events_ win ok

theorem cut (win : Window heap loc s.rows (segmentOf layout_ s.rows))
    (ready : Pending s i before) (op : StoredOpening a b s) :
    ∃k,Cut heap loc layout_ op i k ∧ k≤before+80*op.work := by
  cases i with
  | none => exact ⟨0,rfl,by omega⟩
  | some m =>
    obtain ⟨ok,rfl⟩ := ready
    obtain ⟨k,z,run,row_,tag,fee⟩ := opening_split win ok (bound:=op.bound) op.observed
    obtain ⟨t,issued,cost⟩ := Driver.run (execute win ok run)
    have pos : 0<op.work := by
      rw [StoredOpening.work,clock,OracleArray.State.query]
      split <;> dsimp only <;> omega
    refine ⟨k+2,⟨t,z,issued,row_,tag,by omega⟩,?_⟩
    unfold StoredOpening.work at *
    unfold available opening at *
    split_ifs at * <;> omega

end Schedule

end DCH.Merger.Physical.PaperReplace.Direct.Junction
