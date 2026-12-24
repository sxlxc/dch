module

public import DCH.Merger.Machine.ReplaceTurnLeads

/-! Use the measured source and certificate walks to install the new event directory. Work includes copying the source record projection, extracting visible handles, matching crossings and allocating the two private incident slots. -/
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

theorem Valid.sweep_time (ok : a.Valid) (gp : GeneralPosition I.points) (ex : exclusive I)
    (loc : ids=I.visible.map a.loc) : (a.sweep ids).time≤167*(N)+284 := by
  have row := ok.leads loc
  have raw : a.contacts.ret.length=I.eventSet.card := by
    have count := ok.schedule gp ex loc
    have len := congrArg List.length count.2.1
    simp only [queries,TimeM.ret_bind,TimeM.ret_pure,List.length_map,count.2.2] at len
    exact len.symm
  have card : a.queries.ret.length=I.eventSet.card := by
    simp only [queries,TimeM.ret_bind,TimeM.ret_pure,List.length_map,raw]
  have contacts_ : a.contacts.time=6*(a.main.records.length+1)+1 := (projected _).2
  have size := ok.volume
  unfold ArchiveSpace.volume at size
  have small := event_count I
  have join := (a.leads ids).ret.account a.queries.ret
  rw [sweep,TimeM.time_bind,TimeM.time_bind]
  have time : a.queries.time=a.contacts.time+(6*a.contacts.ret.length+1+0) := by
    simp only [queries,TimeM.time_bind,TimeM.time_pure,TimeM.time_tick]
  omega

def dir (a : Panel I d) := Tips.fresh a.core.ret

def bridges (a : Panel I d) (ids : List ℕ) : TimeM ℕ (Storage × List Layout.Crossing) := do
  let h ← Tips.setup a.base.root a.base.source a.core.ret
  let ms ← a.sweep ids
  Layout.launch h ms

structure Built (a : Panel I d) (ids : List ℕ) (n : ℕ) (addr : Tagged→ℕ) : Prop where
  packet : Packet a.base a.core.ret ids n
  locators : ids=I.visible.map a.loc
  installed : a.base.Installed I (a.base.attach a.core.ret) (a.bridges ids).ret.1
    a.dir addr (a.sweep ids).ret
  contacts : a.base.Addresses I addr (a.bridges ids).ret.2
  sequence : (a.bridges ids).ret.2.map Layout.Crossing.tag=a.queries.ret
  time : a.core.time+n+(a.bridges ids).time≤547*(N)+874
  space : (a.bridges ids).ret.1.keys.card≤5*(N)+4+I.eventSet.card

theorem Valid.bridges (ok : a.Valid) (gp : GeneralPosition I.points) (ex : exclusive I) :
    ∃ids n addr,Built a ids n addr := by
  let ids := I.visible.map a.loc
  have loc : ids=I.visible.map a.loc := rfl
  obtain ⟨n,packet_,bill⟩ := packet ok.paths.base.primary
  obtain ⟨s,tags_,count⟩ := ok.schedule gp ex loc
  have src := (ok.leads loc).1
  obtain ⟨work,addr,initial,keys,seq⟩ := src.launch s ok.paths.base.installed
    (empty_rays (I:=I) (d:=d) ok.ready)
  have cost : a.core.time=246*(N)+161 ∧ a.core.ret.keys.card≤5*(N)+3 := projection ok.paths.primary
  refine ⟨ids,n,addr,packet_,loc,initial,keys,seq.trans tags_,?_,?_⟩
  · have header_ := (Tips.setup_eq a.base.root a.base.source a.core.ret).2
    have total : (a.base.source false).length+(a.base.source true).length=N := by
      rw [←List.length_map (f:=Cell.point),←List.length_map (as:=a.base.source true) (f:=Cell.point),
        ok.paths.primary.points false,ok.paths.primary.points true]
      rfl
    have small := event_count I
    have mt := ok.sweep_time gp ex loc
    rw [Panel.bridges,TimeM.time_bind,TimeM.time_bind]
    change _+(_+(_+(Layout.launch (a.base.attach a.core.ret) _).time))≤_
    omega
  · have size := initial.space
    have attached := Archive.attach_count a.base a.core.ret
    change (Layout.launch (a.base.attach a.core.ret) (a.sweep ids).ret).ret.1.keys.card≤_
    rw [size,attached]
    omega

end Panel

end Switch

end DCH.Merger.Physical.PaperReplace
