module

public import DCH.Unified.Merger.MergerReplaceCycle.Representation
public import DCH.Unified.Merger.MergerReplace.Create
public import DCH.Unified.Merger.MergerReplace.Release
import all DCH.Unified.Merger.MergerReplace.Create
import Mathlib.Tactic

/-! Install the indexes without consuming the caller's report, then reclaim
all of the indexed state through the physical destructor. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplaceCycle
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine
open scoped Classical

abbrev regs := MergerReplace.regs

theorem hregs : 10 ≤ regs := by decide

def upgradeFromBands : Routine regs 10 := upgradeInitRoutine
def reclaimFull : Routine regs 10 := reclaimFullRoutine

theorem upgradeFromBands_runs {d : Directory} {band : ℕ} {I : Inputs} {loc : LocatorTable}
    {base out frame : Rows 10} {ads : List ℕ} (s : Store regs 10)
    (b : CertifiedBands d band I loc base) (legal : I.Legal)
    (heap : s.heap = base ∪ out ∪ frame) (df : base.Disjoint frame)
    (ofr : out.Disjoint frame) (sep : base.Disjoint out)
    (stored : DirStored10 d frame I.points) (keys : out.keys = ads.toFinset)
    (nd : ads.Nodup) (ptr : s.reg 9 = .ptr band)
    (pkt : ReportPacket10 d s.heap loc (s.reg 0) I.visible ads) :
    ∃ t owned dir phi work,
      upgradeFromBands.Runs s t work (C*(1+I.left.length+I.right.length)+frame.keys.card) ∧
      t.heap = owned ∪ out ∪ frame ∧ owned.Disjoint frame ∧ out.Disjoint frame ∧
      owned.Disjoint out ∧ out.keys = ads.toFinset ∧ ads.Nodup ∧
      t.reg 9 = .ptr dir ∧ FullRep d dir I loc phi owned ∧
      ReportPacket10 d t.heap loc (t.reg 0) I.visible ads ∧
      work + phi ≤ C*(1+I.left.length+I.right.length) := by
  rw [rows_union_assoc] at heap
  have dis := rows_disjoint_union_right.mpr ⟨sep,df⟩
  obtain ⟨t,owned,dir,phi,k,go,ht,away,top,keep,inc,ready,cost⟩ :=
    upgradeInitRoutine_runs s b legal heap dis (extendDir ofr stored) ptr
  have sz : out.keys.card ≤ I.left.length+I.right.length := by
    rw [keys,List.toFinset_card_of_nodup nd,MergerReplace.packet_length pkt]
    exact MergerReplace.count I
  obtain ⟨dl,dr⟩ := rows_disjoint_union_right.mp away
  rw [rows_union_card ofr] at go
  refine ⟨t,owned,dir,phi,k,go.mono le_rfl ?_,ht.trans (rows_union_assoc ..).symm,dr,
    ofr,dl,keys,nd,top,.ofMergerRep ready,?_,cost.trans (Nat.mul_le_mul_right _ cap)⟩
  · rw [C,Nat.add_mul,Nat.one_mul]
    omega
  rw [keep]
  apply Report.movePacket pkt
  intro i m
  have hit : i ∈ out := Finmap.mem_keys.mp (keys.symm ▸ List.mem_toFinset.mpr m)
  obtain ⟨r,l⟩ := Finmap.mem_iff.mp (show i ∈ out ∪ frame from Finmap.mem_union.mpr (.inl hit))
  exact (inc _ _ l).trans (by rw [heap]; exact (under dis l).symm)

theorem reclaimFull_runs (d : Directory) (dir : ℕ) (I : Inputs) (loc : LocatorTable)
    (phi : ℕ) (s : Store regs 10) (owned frame : Rows 10)
    (rep : FullRep d dir I loc phi owned)
    (heap : s.heap = owned ∪ frame) (sep : owned.Disjoint frame)
    (ptr : s.reg 9 = .ptr dir) :
    ∃ t work, reclaimFull.Runs s t work s.size ∧ t.heap = frame ∧
      work ≤ C * (1 + owned.keys.card) := by
  obtain ⟨t,k,run,done,cost⟩ :=
    reclaimFullRoutine_runs d dir I loc phi s owned frame rep.toMergerRep heap sep ptr
  exact ⟨t,k,run,done,cost.trans (Nat.mul_le_mul_right _ cap)⟩

end DCH.Unified.Merger.MergerReplaceCycle
