module

public import DCH.Merger.InitialProgram
public import DCH.Merger.Machine.ReplaceStartPorted

/-! Build station seeds by following the fixed-side guard tape.
A crossing carries the adjacent source shells recorded during creation.
Their first address is the key of the corresponding station rank. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Exchange Seeding Cslib.Algorithms.Lean
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

namespace Startup

variable {G K : Finset Shortcut} {tab : CandidateTable (I.side (!d)).toFinset}
  {other : CandidateTable (I.side d).toFinset}
  {a b : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G}
  {s : Sites tab a b} {r : Opposite (K:=K) other s.bands}
local notation "N" => I.left.length+I.right.length

open Source

open CreateShortcuts ClipAccess
namespace Install
variable {A B : List Point} {ha : A=UpperChain A.toFinset} {b : Directional A B ha}
  {xs : List Physical.Cell}

variable {w : Stage I d}

open Stations Catalog
variable {src : List Physical.Cell} {U : Finset Point} {idx : Seeds} {sel : Point → ℕ}
  {z : Point} {x y : Physical.Cell}

def seeds (w : Stage I d) : TimeM ℕ Seeds := do
  TimeM.tick (5*w.tabs.fixed.length+1)
  buildSeeds 0 (w.layout.source (!d)) (w.tabs.fixed.map Prod.snd)

theorem seeded (ok : w.Valid) :
    (seeds w).ret.Valid (w.layout.source (!d)) S w.selected ∧
      (seeds w).time=25*(I.side (!d)).length+2 := by
  obtain ⟨_,pts,nd⟩ := path ok (!d)
  have choice := ok.table.choice
  have ids : (UpperChain S).map w.selected=w.tabs.fixed.map Prod.snd := by
    rw [←w.legal.side_canonical (!d),←choice.points,List.map_map]
    apply List.map_congr_left
    rintro ⟨q,j⟩ h
    exact choice.known h
  have guards := choice.last
  rw [←ids] at guards
  obtain ⟨result,bill⟩ := Stations.build_correct (pts.trans (w.legal.side_canonical (!d))) nd guards
  rw [ids] at result bill
  have count : (w.layout.source (!d)).length=(I.side (!d)).length := by
    rw [←List.length_map (f:=Physical.Cell.point),pts]
  have width : w.tabs.fixed.length=(I.side (!d)).length := by
    rw [←List.length_map (f:=Prod.fst),choice.points]
  refine ⟨result,?_⟩
  simp only [seeds,TimeM.time_bind,TimeM.time_tick,bill]
  omega

theorem across_edge (points : src.map Physical.Cell.point=UpperChain U)
    (hit : Matching.Across U z src (x,y)) : Sweep.SourceEdge src x y := by
  obtain ⟨first,last,adj,_,_⟩ := hit
  change x∈src at first
  change y∈src at last
  change Adjacent (upperVertices U) x.point y.point at adj
  obtain ⟨pre,tail,rfl⟩ := List.mem_iff_append.mp first
  have sort := source_order points
  obtain ⟨_,front,sep⟩ := List.pairwise_append.mp sort
  have rest : y∈tail := by
    rcases List.mem_append.mp last with m|m
    · exact (adj.2.2.1.not_ge (sep y m x List.mem_cons_self).le).elim
    rcases List.mem_cons.mp m with rfl|m
    · exact (adj.2.2.1.ne rfl).elim
    exact m
  cases tail with
  | nil => cases rest
  | cons b bs =>
    rcases List.mem_cons.mp rest with same|m
    · exact ⟨pre,b::bs,rfl,same.symm⟩
    have mid : b.point∈upperVertices U := by
      apply mem_upperChain.mp
      rw [←points]
      exact List.mem_map_of_mem (f:=Physical.Cell.point)
        (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
    obtain ⟨lt,ord⟩ := List.pairwise_cons.mp front
    exact ((List.pairwise_cons.mp ord).1 y m).not_ge
      (adj.2.2.2 _ mid (lt b List.mem_cons_self)) |>.elim

end Install

end Startup

end DCH.Merger.Physical.PaperReplace
