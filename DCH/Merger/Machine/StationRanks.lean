module

public import DCH.Merger.Machine.StationSources
import Mathlib.Tactic

/-! Read the stationary edge at the shell address, including the terminal singleton used by the paper's cursor convention. -/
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

variable {n n' : Names} {pre tail : List SiteKey} {vs : List Stamp}

variable {xs : List Cell} {sel : Point → ℕ} {u w : Cell} {heap : Storage}
  {d : Bool} {src : Bool → List Cell} {proposal : Proposal} {pt : Point}

theorem shell_edge (arc : Sweep.SourceEdge xs u w) :
    ∃i,∃h : i<xs.length,xs[i]=u ∧
      edgeAt (xs.map Cell.point) i (by simpa using h)=⟨u.point,w.point⟩ := by
  obtain ⟨pre,rest,rfl,rfl⟩ := arc
  refine ⟨pre.length,by simp,by simp,?_⟩
  unfold edgeAt
  cases rest with
  | nil => simp [Sweep.tip]
  | cons b rest =>
    have eq : min (pre.length+1) ((pre++u::b::rest).length-1)=pre.length+1 := by
      rw [List.length_append,List.length_cons,List.length_cons]
      omega
    simp only [List.length_map,eq,List.getElem_map]
    simp [List.getElem_append_right,Sweep.tip]

theorem build_correct (points : xs.map Cell.point=UpperChain S) (nd : (xs.map Cell.addr).Nodup)
    (guards : ((UpperChain S).map sel).Nodup) :
    let data := buildSeeds 0 xs ((UpperChain S).map sel)
    data.ret.Valid xs S sel ∧ data.time=20*xs.length+1 := by
  have size : xs.length=(UpperChain S).length := by rw [←points,List.length_map]
  have eq : xs.length=((UpperChain S).map sel).length := by rwa [List.length_map]
  have held (i) (h : i<xs.length) := build_seeds_at 0 nd guards eq i h
  refine ⟨⟨?_,?_⟩,build_seeds_time _ _ _ eq⟩
  · intro p vertex
    obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp (mem_upperChain.mpr vertex)
    have good := (held i (by omega)).2
    have point : xs[i].point=(UpperChain S)[i] := by simp only [←points,List.getElem_map]
    simp only [List.getElem_map,point,zero_add] at good
    exact ⟨_,good,rfl,rfl,h,rfl⟩
  · intro u w arc
    obtain ⟨i,h,m,pos⟩ := shell_edge arc
    have good := (held i h).1
    rw [m,zero_add] at good
    exact ⟨i,by omega,good,by simpa only [points] using pos⟩

end Stations

end DCH.Merger.Physical.PaperReplace
