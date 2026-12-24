module

public import DCH.Merger.ForwardSearchBlank

public import DCH.Merger.Machine.ReplaceThreadBudget
public import DCH.Merger.Machine.ReplaceReleaseDispatch

/-! The search list follows the same contact or blank execution that updates the cabinet. A retained pivot does no work on the search list. -/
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


open Reclaim
namespace Threaded

variable {reuse : Point→Option ℕ} {csp handle : ℕ}
variable {g h : ReversePatch.Links.Store} {time : ℕ}

variable {X : Finset Point} {f : Cabinet I d X} {f₀ : Cabinet I d (I.side (!d)).toFinset}
  {tr : Cabinet.Trace f₀ p L} {silent : Cabinet.BlankTrace f₀ p L lo hi}

variable {Y : Inputs} {w : Depot I d X} {b : CallResult (Depot Y d X)}
  {index : FieldsAt} {lost : List Row} {issued : List Bundle}


def credit (f : Cabinet I d X) (csp : ℕ) :=
  f.arc.threadCredit+22368*(214*f.arc.reserve csp)

structure Charged (f : Cabinet I d X) (L : List Point) (csp : ℕ) (next : Cabinet Y d X)
    (h : ReversePatch.Links.Store) (time : ℕ) : Prop where
  ok : next.arc.threaded h
  cost : time+credit next csp≤credit f csp+rate csp*(1+L.length)
  space : time≤peak csp*(1+I.left.length+I.right.length+L.length)

theorem contact (action : tr.Runs handle lo hi reuse csp) (ok : f₀.Valid)
    (legal : LegalReplace I d p L) (held : f₀.arc.threaded g)
    (space : f₀.arc.threadCredit≤8412*(I.left.length+I.right.length)) :
    ∃h time,tr.repair.UpdateThreads lo hi g h time ∧ Charged f₀ L csp tr.result.state h time := by
  have decode := action.forward.decode action.source ok.shelled.index
    ok.shelled.stationed.ported.tapes.base.main.links
  obtain ⟨data,found,_⟩ := action.decoded
  have visible : f₀.Contact lo hi := by
    by_contra missing
    have empty := decode.2.1.mpr missing
    rw [found] at empty
    cases empty
  obtain ⟨h,time,patch,stable,fee⟩ := action.reverse.threads action.joined action.forward.runs
    action.source action.forward.checked legal rfl visible held
  have paid := action.forward.checked.allowance_cost action.joined 0
  rw [Nat.add_zero] at paid
  have bound := action.forward.checked.allowance_space action.source
  rw [Nat.add_assoc 1 I.left.length I.right.length] at bound
  refine ⟨h,time,patch,stable,pay fee paid,?_⟩
  rw [Nat.add_assoc 1 I.left.length I.right.length]
  exact Threaded.space fee bound space

theorem blank (action : silent.Runs handle reuse)
    (legal : LegalReplace I d p L) (held : f₀.arc.threaded g) :
    Charged f₀ L csp silent.result.state g 0 := by
  have prior := silent.opened.blank_cert legal ∅ ∅ 0
  have updated := ReversePatch.same action.renewed.searches
  have adv : silent.next.arc.threadCredit≤f₀.arc.threadCredit+8352*L.length := by
    simp only [Cabinet.BlankTrace.next,Opened.blankArchive,IndexedArchive.threadCredit,
      Spine.credit,ReversePatch.count,ReversePatch.held,Cabinet.slab,silent.edit.slots,updated,
      columnPotential]
    omega
  refine ⟨?_,?_,Nat.zero_le _⟩
  · change silent.next.arc.threaded g
    exact Spine.Resident.transfer held (silent.edit.slots f₀.arc.forward) updated
  · rw [Nat.zero_add]
    exact quiet adv (quiet_reserve action legal csp)

theorem budget (ok : f.Valid) (gp : GeneralPosition I.points) (ex : exclusive I) :
    f.arc.threadCredit≤8412*(I.left.length+I.right.length) := by
  have src := ok.source
  subst X
  exact Spine.credit_bound _ _ (ok.volume gp ex) (source_count I d)

theorem live (ok : f.Valid) (gp : GeneralPosition I.points) (ex : exclusive I) :
    f.arc.threadSize≤12*(I.left.length+I.right.length) :=
  (ReversePatch.count_le _ _).trans (ok.volume gp ex)

end Threaded

end DCH.Merger.Physical.PaperReplace
