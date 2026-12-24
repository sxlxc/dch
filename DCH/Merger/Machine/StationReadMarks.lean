module

public import DCH.Merger.CreateMarkerArchives
public import DCH.Merger.CreateRetainSite
public import DCH.Merger.GuardLanding
public import DCH.Merger.Machine.GuardGuideRun
import Mathlib.Tactic

/-! Read the actual station addresses and origin columns beside the forward marker cursor. Each station stores its two exit columns. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open EqualityIndex Historical GuardIndex Cslib.Algorithms.Lean
open scoped Classical


namespace Stations

variable {book out : StationStore} {i j k : ℕ}

open Overlay
variable {S T V : Finset Point} {G H : Finset Shortcut} {tab : CandidateTable S}
  {a b c : SiteEnd S T G} {site : Sites tab a b} {v : StationSeed}
  {x y : SiteKey} {ks : List SiteKey}

variable {p q r : SiteEnd S T G} {part : site.Local p q} {n : Names}
  {g : Bool} {h : ℝ} {fuel : ℕ} {es : List (SiteEnd S T G)}
local notation "End" => SiteEnd S T G

variable {data : Exits}
local notation "holds" => StationLine book (Names.atSite n) (Names.port n)

open Set
variable {pins : Point → ℕ} {ps : List Point} {rows : List MarkerRead.Row}

structure StationMark where
  addr : ℕ
  column : ℝ
  faces : ℝ × ℝ

def mark (n : Names) (v : End) : StationMark :=
  ⟨n.atSite v,v.point.1,exits v⟩

def marks (n : Names) (site : Sites tab a b) :=
  (a::site.records).map (mark n)

def readMarks (book : StationStore) : ℕ → List MarkerRead.Row → TimeM ℕ (List StationMark)
  | _,[] => do
    TimeM.tick 1
    return []
  | i,u::us => do
    TimeM.tick 20
    let some z := book i | return []
    let ms ← readMarks book z.next us
    return ⟨i,z.seed.origin.1,u.first.1,u.last.1⟩::ms

theorem readMarks_cost (book : StationStore) (i : ℕ) (rows : List MarkerRead.Row) :
    (readMarks book i rows).time≤20*rows.length+1 := by
  induction rows generalizing i with
  | nil => simp [readMarks]
  | cons v vs ih =>
    simp only [readMarks,TimeM.time_bind,TimeM.time_tick,List.length_cons]
    split
    · rename_i z _
      have tail := ih z.next
      simp only [TimeM.time_bind,TimeM.time_pure]
      omega
    · simp;omega

theorem readMarks_exact (line : holds site) :
    (readMarks book (n.atSite a) site.scanRows).ret=marks n site := by
  induction line with
  | point t z hold =>
    simp [Sites.scanRows,readMarks,hold.read_,hold.seed.1,marks,Sites.records,mark,exits,MarkerRead.row]
  | step c x y left right next prev tail ih =>
    simp only [Sites.scanRows,readMarks,TimeM.ret_bind,left.read_,next,ih,TimeM.ret_pure,left.seed.1]
    rfl

def writeExits (data : Exits) : List StationMark → TimeM ℕ Exits
  | [] => do
    TimeM.tick 1
    return data
  | v::vs => do
    TimeM.tick 8
    writeExits (Function.update data v.addr v.faces) vs

theorem writeExits_cost (data : Exits) (ms : List StationMark) :
    (writeExits data ms).time=8*ms.length+1 := by
  induction ms generalizing data with
  | nil => simp [writeExits]
  | cons v vs ih =>
    simp only [writeExits,TimeM.time_bind,TimeM.time_tick,ih,List.length_cons]
    omega

theorem writeExits_frame (data : Exits) (ms : List StationMark)
    (off : i∉ms.map StationMark.addr) : (writeExits data ms).ret i=data i := by
  induction ms generalizing data with
  | nil => simp [writeExits]
  | cons v vs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at off
    simp only [writeExits,TimeM.ret_bind,ih _ off.2,Function.update_of_ne off.1]

theorem writeExits_hit (data : Exits) {ms : List StationMark} {v : StationMark}
    (nd : (ms.map StationMark.addr).Nodup) (hit : v∈ms) : (writeExits data ms).ret v.addr=v.faces := by
  induction ms generalizing data with
  | nil => contradiction
  | cons u us ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp hit with rfl|m
    · simp only [writeExits,TimeM.ret_bind,writeExits_frame _ _ nd.1,Function.update_self]
    · exact ih _ nd.2 m

end Stations

end DCH.Merger.Physical.PaperReplace
