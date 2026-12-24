module

public import DCH.Merger.Machine.ReplaceTurnSwap

/-! Read a braced archive in the new direction. Extract crossings from the activated records and monotonically match them with the three resident chains. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean ClipAccess
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

namespace Switch
variable {h : Storage} {root : ℕ} {xs : List Cell} {u w : Cell}

open Startup Startup.Source
open Reclaim (Keeps)
variable {u : Layout} {q : Point} {c : Cell} {i j : ℕ}
local notation "N" => I.left.length+I.right.length

open Reclaim
variable {X : Finset Point} {old : Depot I d X}
  {w₀ : Depot I d (I.side (!d)).toFinset}
  {a : Panel I d}

open Startup.Matching
namespace Panel
variable {ids : List ℕ} {n : ℕ} {addr : Tagged → ℕ}

def core (a : Panel I d) := project a.base a.heap

def contacts (a : Panel I d) := crossings (a.low::a.main.records)

def queries (a : Panel I d) : TimeM ℕ (List Tagged) := do
  let raw ← a.contacts
  TimeM.tick (6*raw.length+1)
  pure (raw.map fun e => finiteTag e.point)

theorem Valid.query (ok : a.Valid) (gp : GeneralPosition I.points) (ex : exclusive I) :
    a.queries.ret≠[] ∧ a.queries.ret.toFinset=I.eventSet ∧
    a.queries.ret.Pairwise (fun a b => a.point.1<b.point.1) ∧
    ∀z∈a.queries.ret,z.tag=.finite := by
  simp only [queries,contacts,TimeM.ret_bind,TimeM.ret_pure]
  refine ⟨?_,tags (I:=I) (d:=d) ok.ready ok.legal gp ex,?_,?_⟩
  · rw [(projected _).1,List.flatMap_cons]
    obtain ⟨e,_,_,_,l,_⟩ := ok.ready.boundaries
    have start : siteContact a.low=[e] := by rw [l];rfl
    rw [start]
    simp
  · exact (List.pairwise_map (R:=fun a b : Tagged => a.point.1<b.point.1)).mpr
      (ordered (I:=I) (d:=d) a.main)
  · intro z m
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp m
    rfl

def leads (a : Panel I d) (ids : List ℕ) : TimeM ℕ Leads := do
  TimeM.tick 6
  let visible ← Layout.showCells a.core.ret ids
  pure ⟨a.base.A,a.base.B,visible⟩

theorem Valid.leads (ok : a.Valid) (loc : ids=I.visible.map a.loc) :
    a.base.Known (a.base.attach a.core.ret) I (a.leads ids).ret ∧
    (a.leads ids).ret.size≤2*(N) ∧ (a.leads ids).time≤16*(N)+7 := by
  have base := ok.paths.base
  obtain ⟨_,t⟩ := base.ready
  have held := base.primary.show_rows t.legal loc
  have x := congrArg List.length t.left
  have y := congrArg List.length t.right
  have z := congrArg List.length held.visible
  have packet_ := congrArg List.length loc
  simp only [List.length_map] at x y z packet_
  have bound := visible_length I
  refine ⟨⟨base.attached,held,rfl,rfl⟩,?_,?_⟩
  · change a.base.A.length+a.base.B.length+(Layout.showCells a.core.ret ids).ret.length≤_
    unfold core at *
    omega
  · have spent := Layout.show_time a.core.ret ids
    simp only [Panel.leads,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,spent]
    omega

def sweep (a : Panel I d) (ids : List ℕ) : TimeM ℕ (List Match) := do
  let t ← a.leads ids
  let zs ← a.queries
  t.merge zs

theorem Valid.schedule (ok : a.Valid) (gp : GeneralPosition I.points) (ex : exclusive I)
    (loc : ids=I.visible.map a.loc) :
    Schedule I (a.leads ids).ret (a.sweep ids).ret ∧
    ((a.sweep ids).ret.map Match.tag)=a.queries.ret ∧
    (a.sweep ids).ret.length=I.eventSet.card := by
  obtain ⟨starts,all_,sorted,fin⟩ := ok.query gp ex
  obtain ⟨back,done⟩ := assemble (ok.leads loc).1.shared.toCanonical ok.legal gp ex starts all_ sorted fin
  refine ⟨done,back,?_⟩
  rw [←done.all_,List.toFinset_card_of_nodup done.once,List.length_map]
  rfl

end Panel

end Switch

end DCH.Merger.Physical.PaperReplace
