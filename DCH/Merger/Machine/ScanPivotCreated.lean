module

public import DCH.Merger.Machine.ScanPivotBacklinks
public import DCH.Merger.Machine.ReplaceDirectCreate
import Mathlib.Tactic

/-! Attach the linked descriptor sweep to the actual directional creation trace. The construction charge includes the locator read, sentinel, leaf and parent allocations, both endpoint walks, fresh probes and progress saved by every suspended probe. -/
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
  {ticks : ℕ}
local notation "publicHeap_" => Prod.fst (TimeM.ret (Startup.Archive.bridges arc lay res))
local notation "crossed_" => Prod.snd (TimeM.ret (Startup.Archive.bridges arc lay res))
local notation "forward_" => Seeding.Prepared.front (Startup.Archive.view arc)
local notation "back_" => Seeding.Prepared.back (Startup.Archive.view arc)
local notation "size_" => I.left.length+I.right.length

open Exchange Seeding
variable {b : Builder I d} {ans : CallResult (Active I)}


open EqualityIndex.Pivot.Shared.Incremental


def Model.BuildIndex {X : Finset Point} (w : Model I d X) (time after : ℕ) :=
  ∃m n,w.InputNames m ∧ Provision w.loc w.arc.main n after ∧ time=m+n

theorem Builder.index (exec : b.Runs) (ok : b.Checked) :
    ∃time after,b.model.BuildIndex time after ∧ b.model.Indexed after ∧
      time+after≤1212123*(1+I.left.length+I.right.length) := by
  obtain ⟨n,queue,charge⟩ := boot_queue exec.geometric.first.traces
  rw [←b.arc.view.retained] at queue
  obtain ⟨k,m,init_,ready,fee⟩ := provision b.model.loc queue
  refine ⟨_,m,⟨_,k,ok.valid.names,init_,rfl⟩,ready,?_⟩
  have count : 1+(I.side (!d)).length+(I.side d).length=1+I.left.length+I.right.length := by
    cases d
    · change 1+I.right.length+I.left.length=_
      omega
    · rfl
  have budget := ok.initial.correct.first.cost
  rw [count] at budget
  unfold Seeding.Directional.work at budget
  have card := ok.valid.table_length
  have bound := ok.valid.volume
  unfold ArchiveSpace.volume at bound
  change k+m≤44*(b.model.table.data.size+1)+6000*n+6*b.model.arc.main.records.length at fee
  omega

def indexRate := assembleRate+1212123

def linkedCreateRate (csp : ℕ) := indexRate+linkedEndowment csp

structure IndexedCreation (b : Builder I d) (work after : ℕ) : Prop where
  run : b.Runs
  correct : b.Checked
  index : ∃k,b.model.BuildIndex k after ∧ work=b.time+k
  ready : b.model.Indexed after
  output : b.res.output=I.visible.map b.model.loc
  cost : ∀csp,work+b.model.linkedPhi csp after ≤ linkedCreateRate csp*(1+I.left.length+I.right.length)
  size : b.model.linkedSize≤142*(1+I.left.length+I.right.length)

private theorem assembleIndex {i m n k x y a t z : ℕ} (init : i≤a*(1+x+y))
    (mtr : m+k≤t*(1+x+y)) (reserve : n≤z*(x+y)) :
    i+m+n ≤ (a+t+z)*(1+x+y) := by
  have extra := reserve.trans (Nat.mul_le_mul_left z
    (show x+y≤1+x+y by omega))
  rw [Nat.add_mul (a+t), Nat.add_mul a]
  exact Nat.add_le_add (Nat.add_le_add init ((Nat.le_add_right m k).trans mtr)) extra

theorem Builder.construct (exec : b.Runs) (ok : b.Checked) :
    ∃work after,IndexedCreation b work after := by
  obtain ⟨m,k,index_,ready,paid⟩ := Builder.index exec ok
  refine ⟨b.time+m,k,exec,ok,⟨m,index_,rfl⟩,ready,ok.source.source.handles,?_,ok.valid.linked_size⟩
  intro csp
  exact assembleIndex ok.cost paid (ok.valid.linked_funds ready csp)

variable (d) in
theorem create_indexed (legal : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I)
    (crossed : Crossed S V) : ∃b : Builder I d,∃work after,IndexedCreation b work after := by
  obtain ⟨b,exec,checked⟩ := Builder.build d legal gp ex crossed
  obtain ⟨m,n,created⟩ := Builder.construct exec checked
  exact ⟨b,m,n,created⟩

end Direct
end DCH.Merger.Physical.PaperReplace
