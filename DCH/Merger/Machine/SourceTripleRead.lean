module

public import DCH.Merger.SourceFaceSelect
public import DCH.Merger.Machine.SourceTriple
import Mathlib.Tactic

/-! Apply Shortcuts lines 117–135. The reader uses only the three local shells, their six ports and the endpoint fields. A missing result selects the unknown-shortcut branch. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open EqualityIndex Cslib.Algorithms.Lean
open Set ApplyShortcuts ShortcutRuns
open scoped Classical


namespace ClipAccess
variable {heap : Storage} {root : ℕ} {xs pre post mid : List Cell} {u w : Cell}
  {p : Point} {get : Point → EdgeNames} {T : Finset Point} {H : Finset Shortcut}
  {old : List CutGuard} {g : CutGuard}

open CreateShortcuts
variable {labels : List EdgeNames} {ps ys : List Point} {K : Finset Shortcut}

open SourceFace
variable {slots : SourceFace.Slots} {i : ℕ} {aux : ReverseFingers}

variable {m : Cell} {edge : Point → Option CutGuard}

structure Owners where
  left : Option CutGuard
  center : Option CutGuard
  right : Option CutGuard

/-- Six slot reads, coordinate tests, compacting the list and returning
the packet cost 96 units. Charge each remaining endpoint lookup and
list cell, and three short-circuit height tests per candidate. -/
def readOwners (slots : SourceFace.Slots) (edge : Point → Option CutGuard) (u m w : Cell) :
    TimeM ℕ (Option Owners) := do
  let ps := readThree slots u m w
  TimeM.tick 96
  if ps.isEmpty then return none
  let gs := hits edge ps
  TimeM.tick (12*ps.length+72*gs.length)
  return some ⟨pick gs u.point,pick gs m.point,pick gs w.point⟩

theorem values_size (s : SourceFace.Ports) : (values s).length≤2 := by
  unfold values
  cases s.first <;> cases s.second <;> simp

theorem read_size (slots : SourceFace.Slots) (u m w : Cell) :
    (readThree slots u m w).length≤6 := by
  have a := values_size (slots u.addr)
  have b := values_size (slots m.addr)
  have c := values_size (slots w.addr)
  apply (List.length_filter_le ..).trans
  rw [List.length_append,List.length_append]
  omega

theorem read_cost (slots : SourceFace.Slots) (edge : Point → Option CutGuard) (u m w : Cell) :
    (readOwners slots edge u m w).time≤600 := by
  have size := read_size slots u m w
  have fee : (hits edge (readThree slots u m w)).length≤6 := (List.length_filterMap_le ..).trans size
  unfold readOwners
  simp only [TimeM.time_bind,TimeM.time_tick]
  split <;> simp only [TimeM.time_bind,TimeM.time_tick,TimeM.time_pure] <;> omega

theorem Triple.blank (tr : Triple xs T u m w) (index : Extents T H old)
    (stored : PortIndex xs T H slots) :
    (readOwners slots edge u m w).ret=none ↔ ∃g∈old,g.lo<u.point.1 ∧ w.point.1<g.hi := by
  have data := tr.contacts index stored
  have center := (source_adjacent tr.points tr.left tr.before).2.1
  rw [←blank_iff index center ⟨tr.before.le,tr.after.le⟩,←data.seen]
  simp [readOwners,TimeM.ret_bind]
  split <;> simp_all

def Owners.Matches (owners : Owners) (fetch : Shortcut → CutGuard)
    (l p r : MarkedVertex) :=
  owners.left=l.owner.map fetch ∧ owners.center=p.owner.map fetch ∧ owners.right=r.owner.map fetch

theorem Triple.matched (tr : Triple xs T u m w) (index : Extents T H old)
    (stored : PortIndex xs T H slots) (inc : Incidences old edge)
    {fetch : Shortcut → CutGuard} (reads : ShortcutExtentRepair.Addressed old fetch)
    {o : Owners} (obtained : (readOwners slots edge u m w).ret=some o)
    {l p r : MarkedVertex} (ml : l.p=u.point) (mp : p.p=m.point) (mr : r.p=w.point)
    (vl : l.Valid H) (vp : p.Valid H) (vr : r.Valid H) : o.Matches fetch l p r := by
  have data := tr.contacts index stored
  have seen : readThree slots u m w≠[] := by
    intro eq
    simp [readOwners,eq] at obtained
  have a := source_adjacent tr.points tr.left tr.before
  have b := source_adjacent tr.points tr.right tr.after
  have width := (tr.before.trans tr.after).le
  simp [readOwners,seen,TimeM.ret_bind] at obtained
  subst o
  exact ⟨by rw [←ml];exact data.mark seen index inc (ml.symm ▸ a.1) (by rw [ml];exact ⟨le_rfl,width⟩) vl reads,
    by rw [←mp];exact data.mark seen index inc (mp.symm ▸ b.1) (by rw [mp];exact ⟨tr.before.le,tr.after.le⟩) vp reads,
    by rw [←mr];exact data.mark seen index inc (mr.symm ▸ b.2.1) (by rw [mr];exact ⟨width,le_rfl⟩) vr reads⟩

end ClipAccess

end DCH.Merger.Physical.PaperReplace
