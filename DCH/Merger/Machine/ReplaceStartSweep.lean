module

public import DCH.Merger.InitialProgram
public import DCH.Merger.Machine.ReplaceStartImage
public import DCH.Merger.Machine.ReplaceStartCrossings

/-! Run the equality sweep from the geometrically constructed
certificate using the list of public locators from creation. -/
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

open Source Matching
namespace Archive
variable {legal : I.Legal} {u : Layout} {res : Source.Result} {v : Archive I d legal}

def contacts (v : Archive I d legal) := crossings (.equality v.low::v.view.front.records)

def queries (v : Archive I d legal) : TimeM ℕ (List Tagged) := do
  let raw ← v.contacts
  TimeM.tick (6*raw.length+1)
  pure (raw.map fun e => finiteTag e.point)

theorem query_spec (v : Archive I d legal) (gp : GeneralPosition I.points) (ex : exclusive I) :
    v.queries.ret≠[] ∧ v.queries.ret.toFinset=I.eventSet ∧
    v.queries.ret.Pairwise (fun a b => a.point.1<b.point.1) ∧
    ∀z∈v.queries.ret,z.tag=.finite := by
  simp only [queries,contacts,TimeM.ret_bind,TimeM.ret_pure]
  refine ⟨?_,tags (I:=I) (d:=d) v.view.initial legal gp ex,?_,?_⟩
  · rw [(projected _).1,List.flatMap_cons]
    simp [siteContact]
  · exact (List.pairwise_map (R:=fun a b : Tagged => a.point.1<b.point.1)).mpr
      (ordered (I:=I) (d:=d) v.view.front)
  · intro z m
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp m
    rfl

def rows (u : Layout) (res : Source.Result) : TimeM ℕ Leads := do
  TimeM.tick 6
  let visible ← Layout.showCells res.state.heap res.output
  pure ⟨u.A,u.B,visible⟩

theorem row_spec (base : Source.Ready I u res) :
    u.Known (u.attach res.state.heap) I (rows u res).ret ∧
    (rows u res).ret.size≤2*(N) ∧ (rows u res).time≤16*(N)+7 ∧
    (u.source false).length+(u.source true).length=N := by
  obtain ⟨_,p⟩ := base.base.ready
  have held := base.base.primary.show_rows p.legal base.handles
  have x := congrArg List.length p.left
  have y := congrArg List.length p.right
  have z := congrArg List.length held.visible
  have packet := congrArg List.length base.handles
  simp only [List.length_map] at x y z packet
  have bound := visible_length I
  refine ⟨⟨base.base.attached,held,rfl,rfl⟩,?_,?_,?_⟩
  · change u.A.length+u.B.length+(Layout.showCells res.state.heap res.output).ret.length≤_
    omega
  · rw [rows,TimeM.time_bind,TimeM.time_tick,TimeM.time_bind,TimeM.time_pure]
    have spent := Layout.show_time res.state.heap res.output
    omega
  · exact congrArg₂ Nat.add x y

def sweep (v : Archive I d legal) (u : Layout) (res : Source.Result) : TimeM ℕ (List Match) := do
  let t ← rows u res
  let zs ← v.queries
  t.merge zs

theorem sweep_spec (v : Archive I d legal) (base : Source.Ready I u res)
    (gp : GeneralPosition I.points) (ex : exclusive I) :
    Schedule I (rows u res).ret (v.sweep u res).ret ∧
    ((v.sweep u res).ret.map Match.tag)=v.queries.ret ∧
    (v.sweep u res).ret.length=I.eventSet.card := by
  obtain ⟨starts,all_,sorted,fin⟩ := v.query_spec gp ex
  obtain ⟨back,done⟩ := assemble (row_spec base).1.shared.toCanonical legal gp ex starts all_ sorted fin
  refine ⟨done,back,?_⟩
  rw [←done.all_,List.toFinset_card_of_nodup done.once,List.length_map]
  rfl

theorem sweep_time (ok : v.Valid) (base : Source.Ready I u res)
    (gp : GeneralPosition I.points) (ex : exclusive I) :
    (v.sweep u res).time≤167*(N)+284 := by
  have row := row_spec base
  have raw : v.contacts.ret.length=I.eventSet.card := by
    have count := v.sweep_spec base gp ex
    have len := congrArg List.length count.2.1
    simp only [queries,TimeM.ret_bind,TimeM.ret_pure,List.length_map,count.2.2] at len
    exact len.symm
  have card : v.queries.ret.length=I.eventSet.card := by
    simp only [queries,TimeM.ret_bind,TimeM.ret_pure,List.length_map,raw]
  have contacts_ : v.contacts.time=6*(v.view.front.records.length+1)+1 :=
    (projected _).2
  have size := ok.space
  unfold ArchiveSpace.volume at size
  have small := event_count I
  have join := (rows u res).ret.account v.queries.ret
  rw [sweep,TimeM.time_bind,TimeM.time_bind]
  have time : v.queries.time=v.contacts.time+(6*v.contacts.ret.length+1+0) := by
    simp only [queries,TimeM.time_bind,TimeM.time_pure,TimeM.time_tick]
  omega

end Archive

end Startup

end DCH.Merger.Physical.PaperReplace
