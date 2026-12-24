module

public import DCH.Merger.Machine.ReplaceDirectBuilder

import Mathlib.Tactic

/-! Existence of the linear construction from the two input chains and a bracketed domain. The returned heap is the one produced by the bridge sweep. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts ReverseJobs
open ReversePatch
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)


namespace Direct

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
  {x : Opened s u p L} {csp handle : ℕ} {slice : RepairSlice x}

open Startup.Source Startup.Install
open Startup.Catalog
variable {legal : I.Legal} {lay : Layout} {res : Startup.Source.Result}
  {arc : Startup.Archive I d legal} {addr : Tagged → ℕ}
  {cs : List Layout.Crossing} {rs : List Startup.Catalog.Record}
  {g : ReversePatch.Links.Store} {book : Spine.PinTables} {ids : Spine.Markers} {cache : Spine.Cache}
  {ticks cost : ℕ}
local notation "publicHeap_" => Prod.fst (TimeM.ret (Startup.Archive.bridges arc lay res))
local notation "crossed_" => Prod.snd (TimeM.ret (Startup.Archive.bridges arc lay res))
local notation "forward_" => Seeding.Prepared.front (Startup.Archive.view arc)
local notation "back_" => Seeding.Prepared.back (Startup.Archive.view arc)
local notation "size_" => I.left.length+I.right.length

open Exchange Seeding

variable (d) in
theorem Builder.build (legal : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I)
    (crossed : Crossed S V) :
    ∃b : Builder I d,b.Runs ∧ b.Checked := by
  obtain ⟨arc,lay,res,addr,geo,code,ok,base,_⟩ := Startup.Archive.start d legal gp ex crossed
  have src := base.source.base.primary
  obtain ⟨⟨m,mr,mv⟩,mt⟩ := Access.create geo.first ok.correct.first
    (legal.side_canonical d) (Switch.source_thread src d).1 (src.points d)
  obtain ⟨⟨f,fr,fv⟩,ft⟩ := Access.create geo.second ok.correct.second
    (legal.side_canonical (!d)) (Switch.source_thread src (!d)).1 (src.points (!d))
  have len₁ := clip_size geo.first (legal.side_canonical d)
  have len₂ := clip_size geo.second (legal.side_canonical (!d))
  have sum : (I.side d).length+(I.side (!d)).length=size_ := by
    cases d
    · rfl
    · exact Nat.add_comm _ _
  have sizes := (Nat.add_le_add len₁ len₂).trans_eq sum
  obtain ⟨g,pins,time,loaded,live,fields_,mounted⟩ := Spine.mount_fields
    arc.view.front arc.view.back arc.view.initial.boundaries ok.space sizes
      ok.correct.first.clipped ok.correct.second.clipped
  obtain ⟨atlas,links⟩ := base.installed.links
  have cols (q) (h : finiteTag q∈finiteTags I) :
      Column (arc.bridges lay res).ret.1 (addr (finiteTag q),q.1) :=
    links.events.finite.column _ (Finset.mem_filter.mp h).1 rfl
  obtain ⟨ids,cache,ticks,filled,seen,indexed,cost⟩ := initialize_fields (records base.contacts).1
    (cover ok base gp ex) cols live arc.view.initial ok.space
  let b : Builder I d := ⟨legal,arc,lay,res,addr,atlas,⟨m,f⟩,g,pins,ids,cache,time,ticks⟩
  refine ⟨b,⟨geo,code,mr,fr,loaded,filled⟩,ok,base,links,mv,fv,?_,live,fields_,seen,indexed,mounted,cost⟩
  change Access.work arc.plan.left res.state.heap (headers lay.l lay.r d) (lay.source d)+
    Access.work arc.plan.right res.state.heap (headers lay.l lay.r (!d)) (lay.source (!d))≤_
  omega

end Direct

end DCH.Merger.Physical.PaperReplace
