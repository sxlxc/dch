module

public import DCH.Merger.Machine.ReplaceScheduledLayout

/-! The finite search consumes its queue cursor. Save it once, before
searching, to publish the new endpoint index without a lookup or a second
traversal of either input chain. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

def saveTickets : Code := assign (.copy 36 72)
def savedTickets (s : Mem) := s.put 72 (s.reg 36)

theorem savedTickets.reg {s : Mem} {i : Reg} (ne : i≠72) : (savedTickets s).reg i=s.reg i :=
  Function.update_of_ne ne ..

theorem save_tickets {W : Context} {I K p s qs dir old now}
    (prep : Prepared W I K p s) (queued : Scheduled W I K p s qs) (phys : PhysicalRays W dir old now s) :
    let u := savedTickets s
    (saveTickets.code 5).Runs s u 1 s.size ∧ Prepared W I K p u ∧ Scheduled W I K p u qs ∧
      PhysicalRays W dir old now u ∧ u.reg 72=nextAt (FiniteQueue.ids qs) .nil := by
  let u := savedTickets s
  have op : saveTickets.exec s=some u := rfl
  have same (k : Reg) (ne : k≠72) : u.reg k=s.reg k := savedTickets.reg ne
  have saved (g) : SavedRows u g (W.xs g) (W.bank g) := by
    obtain ⟨fits,live,sep,rows,heads⟩ := prep.scene.saved g
    exact ⟨fits,live,sep,rows,fun f => (same _ (by cases g <;> cases f <;> decide)).trans (heads f)⟩
  have scene : CrossingRoute.Scene K u W.xs W.roots W.bank W.loc W.room :=
    ⟨prep.scene.sources,prep.scene.points,fun g => (same _ (by cases g <;> decide)).trans (prep.scene.headers g),
      saved,prep.scene.back,prep.scene.alive,prep.scene.slots,prep.scene.apart⟩
  refine ⟨(Script.sound _ 5 op).1,⟨scene,prep.contacts,prep.public_,prep.retired,?_,prep.lo,prep.hi⟩,
    ⟨queued.valid,(same _ (by decide)).trans queued.head_,queued.links,queued.ids,queued.tags,queued.issued,queued.complete⟩,
    ⟨phys.table,phys.cache,phys.stored,?_,(same _ (by decide)).trans phys.port⟩,?_⟩
  · obtain ⟨a,b,c,d,e,f⟩ := prep.words
    exact ⟨(same _ (by decide)).trans a,(same _ (by decide)).trans b,(same _ (by decide)).trans c,
      (same _ (by decide)).trans d,(same _ (by decide)).trans e,(same _ (by decide)).trans f⟩
  · intro i
    exact (same _ (by obtain ⟨g,f⟩ := i;cases g <;> cases f <;> decide)).trans (phys.regs i)
  · simpa [u,savedTickets,Store.put] using queued.head_

def dispatchQueue (d : Bool) : Routine (R+R) F :=
  .seq (low 5) (finiteEntry d) ((saveTickets.code 5).bank R)

def dispatchWork (d : Bool) (n : ℕ) := SupportSeek.phaseCost d n+updateCost+53

def dispatchConstant := max (SupportSeek.finiteCost false 0) (SupportSeek.finiteCost true 0)+
  (SupportSeek.step false).cost+(SupportSeek.step true).cost+4+1+EndpointIndex.purgeCost 12+updateCost+53

theorem dispatch_linear (d : Bool) (n : ℕ) : dispatchWork d n≤dispatchConstant*(1+n) := by
  have le := SupportSeek.phaseCost_linear d n
  unfold dispatchWork dispatchConstant
  rw [Nat.add_mul,Nat.add_mul]
  have extra := Nat.mul_le_mul_left updateCost (show 1≤1+n by omega)
  rw [Nat.mul_one] at extra
  omega

end DCH.Merger.Physical.PaperReplace
