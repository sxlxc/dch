module

public import DCH.Merger.InitialProgram
public import DCH.Merger.Machine.ReplaceStartSweep
public import DCH.Merger.Machine.ReplaceStartHandoff

/-! End-to-end creation of the source and bridge portion. All
programs below run from a legal pair of inputs. In particular the old
partner table is an output of the program. -/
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

def bridges (v : Archive I d legal) (u : Layout) (res : Source.Result) :
    TimeM ℕ (Storage × List Layout.Crossing) := do
  let h ← Tips.setup u.root u.source res.state.heap
  let ms ← v.sweep u res
  Layout.launch h ms

def startDir (res : Source.Result) := Tips.fresh res.state.heap

structure Built (v : Archive I d legal) (u : Layout) (res : Source.Result)
    (addr : Tagged→ℕ) : Prop where
  source : Source.Ready I u res
  installed : u.Installed I (u.attach res.state.heap) (v.bridges u res).ret.1
    (startDir res) addr (v.sweep u res).ret
  contacts : u.Addresses I addr (v.bridges u res).ret.2
  sequence : (v.bridges u res).ret.2.map Layout.Crossing.tag=v.queries.ret
  time : (v.bridges u res).time≤275*(N)+706
  space : (v.bridges u res).ret.1.keys.card≤5*(N)+4+I.eventSet.card

theorem attach_count (u : Layout) (h : Storage) :
    (u.attach h).keys.card=h.keys.card+1 := by
  rw [Layout.attach,Tips.keys,Finset.card_insert_of_notMem (EventPacket.absent _)]

theorem run_bridges (ok : v.Valid) (base : Source.Ready I u res)
    (gp : GeneralPosition I.points) (ex : exclusive I) :
    ∃addr,v.Built u res addr := by
  obtain ⟨p,_,_,len⟩ := row_spec base
  obtain ⟨s,tags_,count⟩ := v.sweep_spec base gp ex
  obtain ⟨work,addr,initial,keys,seq⟩ := p.launch s base.base.installed
    (empty_rays (I:=I) (d:=d) v.view.initial)
  refine ⟨addr,base,initial,keys,seq.trans tags_,?_,?_⟩
  · have header := (Tips.setup_eq u.root u.source res.state.heap).2
    have small := event_count I
    have mt := sweep_time ok base gp ex
    rw [bridges,TimeM.time_bind,TimeM.time_bind]
    change _+(_+(Layout.launch (u.attach res.state.heap) _).time)≤_
    omega
  · have size := initial.space
    have attached := attach_count u res.state.heap
    change (Layout.launch (u.attach res.state.heap) (v.sweep u res).ret).ret.1.keys.card≤_
    rw [size,attached]
    have slots := Nat.add_le_add base.space (le_refl 1)
    exact Nat.add_le_add slots (le_refl _)

def elapsed (v : Archive I d legal) (u : Layout) (res : Source.Result) :=
  v.plan.work+Source.time I res+(v.bridges u res).time

def initialRate (csp : ℕ) := 476+Startup.rate csp+Source.rate+706

theorem account (ok : v.Valid) {addr : Tagged→ℕ} (built : v.Built u res addr) (csp : ℕ) :
    v.elapsed u res+phi (I:=I) (d:=d) v.view.front v.view.back csp≤
      initialRate csp*(1+I.left.length+I.right.length) := by
  have first := ok.paid csp
  have second_ := built.source.work
  have last := built.time
  rw [elapsed,initialRate,Nat.add_mul,Nat.add_mul]
  omega

variable (d) in
theorem start (legal : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I)
    (crossed : Crossed S V) :
    ∃(v : Archive I d legal) (u : Layout) (res : Source.Result) (addr : Tagged→ℕ),
      v.Runs ∧ Source.Executes I res ∧ v.Valid ∧ v.Built u res addr ∧
      ∀csp,v.elapsed u res+phi (I:=I) (d:=d) v.view.front v.view.back csp≤
        initialRate csp*(1+I.left.length+I.right.length) := by
  obtain ⟨v,run,ok⟩ := create d legal gp ex crossed
  obtain ⟨res,u,code,base⟩ := Source.create legal
  obtain ⟨addr,built⟩ := run_bridges ok base gp ex
  exact ⟨v,u,res,addr,run,code,ok,built,account ok built⟩

end Archive

end Startup

end DCH.Merger.Physical.PaperReplace
