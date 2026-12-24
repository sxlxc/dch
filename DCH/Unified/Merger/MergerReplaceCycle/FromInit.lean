module

public import DCH.Unified.Merger.MergerInit.Access
public import DCH.Unified.Merger.MergerReplaceCycle.Lifecycle
import Mathlib.Tactic

/-! The native initializer supplies the two linked directional families
and uses the same selection predicate as the replacement ledger. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplaceCycle
open PointerMachine HeapFrame DCH.Merger
open DCH.JoinDelete.Physical (Directory)
open MergerReplace MergerInit
open scoped Classical

theorem initial_selections (I : Inputs) : selectedOrigins I = selectedPoints I := rfl

theorem certifiedBands {d : Directory} {I : Inputs} {band : ℕ} {loc : LocatorTable}
    {owned : Rows 10} (a : FullMergerState d band I loc owned) :
    CertifiedBands d band I loc owned :=
  ⟨a.layout,a.linked.1,a.closed_ptrs,a.live_space⟩

/-- Compose an initializer using a larger register file with the upgrade.
The initial potential is replaced by the full credit and tree balance. -/
theorem finishCreate_runs {n : ℕ} {init : Routine (regs+n) 10} {d : Directory}
    {s u : Store (regs+n) 10} {I : Inputs} {loc : LocatorTable} {base out frame : Rows 10}
    {ads : List ℕ} {band k rate : ℕ} (stored : DirStored10 d frame I.points)
    (start : init.Runs s u k (rate*(1+I.left.length+I.right.length)+frame.keys.card))
    (fee : k + initPotential I ≤ rate*(1+I.left.length+I.right.length))
    (rep : FullMergerState d band I loc base)
    (heap : u.heap = base ∪ out ∪ frame) (df : base.Disjoint frame)
    (ofr : out.Disjoint frame) (sep : base.Disjoint out) (keys : out.keys = ads.toFinset)
    (nd : ads.Nodup) (ptr : u.reg ⟨9,by have := hregs;omega⟩ = .ptr band)
    (pkt : ReportPacket10 d u.heap loc (u.reg ⟨0,by have := hregs;omega⟩) I.visible ads) :
    ∃ t owned dir phi work,
      (finishCreate init).Runs s t work
        ((rate+C)*(1+I.left.length+I.right.length)+frame.keys.card) ∧
      t.heap = owned ∪ out ∪ frame ∧ owned.Disjoint frame ∧ out.Disjoint frame ∧
      owned.Disjoint out ∧ out.keys = ads.toFinset ∧ ads.Nodup ∧
      t.reg ⟨9,by have : 10 ≤ MergerReplace.regs := hregs;omega⟩ = .ptr dir ∧ FullRep d dir I loc phi owned ∧
      ReportPacket10 d t.heap loc (t.reg ⟨0,by have : 10 ≤ MergerReplace.regs := hregs;omega⟩) I.visible ads ∧
      work + phi ≤ (rate+C)*(1+I.left.length+I.right.length) := by
  obtain ⟨t,h,i,p,w,go,ht,dis,fo,dp,sz,na,root,ready,report,cost⟩ :=
    MergerReplace.finishCreate_runs rep.legal stored start ((Nat.le_add_right ..).trans fee)
      (certifiedBands rep) heap df ofr sep keys nd ptr pkt
  rw [C,← Nat.add_assoc]
  exact ⟨t,h,i,p,w,go,ht,dis,fo,dp,sz,na,root,.ofMergerRep ready,report,cost⟩

end DCH.Unified.Merger.MergerReplaceCycle
