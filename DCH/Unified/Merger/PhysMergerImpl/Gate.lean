module

public import DCH.Unified.Merger.PhysMergerImpl.Retained
public import DCH.Unified.Merger.PhysMergerImpl.Release
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical


open MergerReplaceCycle (total scratch enough)

local notation "publicRate" => (MergerInit.C_init+C+1)

private theorem rateBound (x y : ℕ) : y ≤ x+y+1 := by omega

def low (i : Fin regs) : Fin total := Fin.castAdd scratch i

/-- Dispatch in the same register file as the public initializer. The
retained branch is complete and does not enter the repair code. -/
def gate (repair : Routine total 10) : Routine total 10 :=
  .seq (low 8) (dispatchRoutine.bank scratch)
    (ifEq (low 0) (low 2) (Routine.skip total 10) repair)

theorem gate_retained_runs (repair : Routine total 10) (d d' : Directory) (dir : ℕ) (I : Inputs) (loc : LocatorTable)
    (phi : ℕ) (side : Bool) (p : Point) (L : List Point)
    (s : Store total 10) (owned frame : Rows 10) (lAddrs : List ℕ)
    (rep : PhysRep d dir I loc phi owned)
    (same : ∀ q ∈ I.points, d'.base q = d.base q) (legal : LegalReplace I side p L)
    (heap : s.heap = owned ∪ frame) (sep : owned.Disjoint frame)
    (dirStored : DirStored10 d' frame (I.points ∪ L.toFinset))
    (root : s.reg (low 9) = .ptr dir) (cur : s.reg (low 0) = .ptr (loc.locate p))
    (pkt : Packet10 d' frame (s.reg (low 1)) L lAddrs) (kept : p ∈ L) :
    let J := I.replace side p L
    let report := I.report J
    ∃ t owned' outRows loc' phi' work outAddrs,
      (gate repair).Runs s t work
        (publicRate * (1 + I.left.length + I.right.length + L.length) + frame.keys.card) ∧
      t.heap = owned' ∪ outRows ∪ frame ∧
      owned'.Disjoint frame ∧ outRows.Disjoint frame ∧ owned'.Disjoint outRows ∧
      outRows.keys = outAddrs.toFinset ∧ outAddrs.Nodup ∧
      t.reg (low 9) = .ptr dir ∧ PhysRep d' dir J loc' phi' owned' ∧
      (∀ q ∈ I.visible, q ∈ J.visible → loc'.locate q = loc.locate q) ∧
      ReportPacket10 d' t.heap loc' (t.reg (low 0)) report outAddrs ∧
      work + phi' ≤ phi + publicRate * (1 + L.length + report.length) := by
  obtain ⟨t,run,ht,ptr,_,cases⟩ := classify_runs (s:=s.base (R:=regs) (K:=scratch))
    rep same legal heap sep dirStored root cur pkt
  obtain ⟨_,nil,zero,fixed⟩ := cases.resolve_right (fun x => x.1 kept)
  let extra := s.extra (R:=regs) (K:=scratch)
  have lift := dispatchRoutine.bank_runs extra run
  unfold extra at lift
  rw [Store.extend_base] at lift
  have low' (i : Fin regs) : (t.extend extra).reg (low i) = t.reg i := by
    simp [low,Store.extend]
  have eq : (t.extend extra).reg (low 0) = (t.extend extra).reg (low 2) := by
    rw [low',low',zero,nil]
  have done := ifEq_true (Q:=repair) eq (Routine.skip_runs _)
  have empty : I.report I = [] := by simp [Inputs.report,List.filter_eq_nil_iff]
  dsimp only
  rw [fixed,empty]
  have sz : s.size ≤ publicRate * (1 + I.left.length + I.right.length + L.length) + frame.keys.card := by
    rw [Store.size,heap,rows_union_card sep]
    exact Nat.add_le_add_right (rep.live_space.trans (Nat.mul_le_mul (rateBound MergerInit.C_init C) (by omega))) _
  have size : (t.extend extra).size ≤ s.size := lift.output_size
  refine ⟨_,owned,∅,loc,phi,11,[],(Routine.seq_runs (low 8) lift done).mono le_rfl ?_,
    ?_,sep,fun _ m _ => Finmap.notMem_empty m,fun _ _ m => Finmap.notMem_empty m,
    by simp,by simp,(low' 9).trans ptr,rep.rep_congr_dir same,fun _ _ _ => rfl,
    (low' 0).trans zero,?_⟩
  · exact max_le sz (max_le (size.trans sz) (size.trans sz))
  · change t.heap = _
    simpa using ht.trans heap
  have le := Nat.mul_le_mul_right (1+L.length+([] : List Point).length) (C_lower.trans (rateBound MergerInit.C_init C))
  omega

end DCH.Unified.Merger.PhysMergerImpl
