module

public import DCH.Merger.Machine.ReplaceDirectCandidateStep
public import DCH.Merger.Machine.ReplaceLostPayload
public import DCH.Machine.Call
import Mathlib.Tactic

/-! Apply Shortcuts can choose the repair branch on the source heap
before constructing a phase plan. A failed shell read and a successful
read of a blank interval have distinct return values. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open Cslib.Algorithms.Lean ClipAccess CreateShortcuts SharedHandle.Alignment

theorem SourceRun.unique {was : Storage} {d : Bool} {handle : ℕ} {L : List Point}
    {reuse : Point → Option ℕ} {t m t' m' : Mem}
    (a : SourceRun was d handle L reuse t m) (b : SourceRun was d handle L reuse t' m') :
    t=t' ∧ m=m' := by
  have unique {P : Routine R F} {s u v : Mem} {k h j g : ℕ}
      (a : P.Runs s u k h) (b : P.Runs s v j g) : u=v := by
    obtain ⟨_,x,c,_⟩ := a.call
    obtain ⟨_,y,e,_⟩ := b.call
    exact x.symm.trans ((congrArg P.memory (c.unique e).1).trans y)
  exact ⟨unique a.splice b.splice,unique a.execute b.execute⟩

namespace Direct
namespace CandidateRead

/-- Registers 7 and 8 carry the two neighbors. The locator still
points to the retiring shell in the requested lane. Eight units
cover reading these addresses, validating the three results and
returning the branch tag. Each payload read is charged separately. -/
def gate (m : Mem) (d : Bool) (handle : ℕ) (ports : SourceFace.Slots) (edge : Fields) :
    TimeM ℕ (Option (Option Decode)) := do
  TimeM.tick 8
  let .ptr l := m.reg 7 | return none
  let .ptr r := m.reg 8 | return none
  let some (.ptr p) := read m.heap handle (SharedHandle.side d) | return none
  let some a ← CrossingFields.fetch m.heap l | return none
  let some b ← CrossingFields.fetch m.heap p | return none
  let some c ← CrossingFields.fetch m.heap r | return none
  let result ← decodeOwners ports edge a b c
  return some result

theorem gate_eq {m : Mem} {d : Bool} {handle : ℕ} {a b c : Cell}
    (lp : m.reg 7=.ptr a.addr) (rp : m.reg 8=.ptr c.addr)
    (mid : read m.heap handle (SharedHandle.side d)=some (.ptr b.addr))
    (l : HasPayload m.heap a) (z : HasPayload m.heap b) (r : HasPayload m.heap c)
    (ports : SourceFace.Slots) (edge : Fields) :
    (gate m d handle ports edge).ret=some (decodeOwners ports edge a b c).ret ∧
    (gate m d handle ports edge).time=(decodeOwners ports edge a b c).time+32 := by
  have x := CrossingFields.fetched l
  have y := CrossingFields.fetched z
  have w := CrossingFields.fetched r
  simp only [gate,lp,rp,mid,x.1,x.2,y.1,y.2,w.1,w.2,TimeM.ret_bind,TimeM.time_bind,
    TimeM.ret_pure,TimeM.time_pure,TimeM.time_tick]
  exact ⟨trivial,by omega⟩

end CandidateRead
variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
  {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
  {x : Opened s u p L} {cells_ : StorageView} {guide : Stations.Guide}

theorem Open.gate (step : Open x (locate s.es p) lo hi reuse)
    (rep : Presented s u cells_ guide) (legal : LegalReplace I d p L) (edge : Fields) :
    let test := CandidateRead.gate x.v d (locate s.es p) guide.contacts edge
    test.ret=some (x.localRead guide.contacts edge).ret ∧
    test.time=(x.localRead guide.contacts edge).time+32 ∧
    (test.ret=some none ↔ ¬SourceFace.Covered (I.side d).toFinset u.G lo.1 hi.1) := by
  obtain ⟨entry⟩ := step.entry
  obtain ⟨tr,lp,rp,l,r⟩ := step.region.triple (SourceImage.points rep.bridge d) rep.ready.domain
  obtain ⟨sh,_,_⟩ := step.blank_shells rep
  obtain ⟨pre,tail,_,_,now⟩ := sh.change
  have atLeft : x.leftCell∈x.post.chain d := by rw [now];simp
  have atRight : x.rightCell∈x.post.chain d := by rw [now];simp
  have mid := entry.pivot.1
  rw [x.post.stable p legal.exposed] at mid
  have thread := entry.scene.sources d
  obtain ⟨same,cost⟩ := CandidateRead.gate_eq ((entry.ports 7 (by decide)).trans lp)
    ((entry.ports 8 (by decide)).trans rp) mid (SourceSplice.Chain.hasPayload thread.cells atLeft)
    entry.pivot.2 (SourceSplice.Chain.hasPayload thread.cells atRight) guide.contacts edge
  refine ⟨same,cost,?_⟩
  rw [same,Option.some.injEq,←l,←r]
  simp only [decodeOwners,TimeM.ret_bind,TimeM.ret_pure,Option.map_eq_none_iff]
  have vertex := (source_adjacent tr.points tr.left tr.before).2.1
  exact (tr.blank rep.marks.extents rep.contacts.index).trans
    (SourceFace.blank_iff rep.marks.extents vertex ⟨tr.before.le,tr.after.le⟩).symm

end Direct
end DCH.Merger.Physical.PaperReplace
