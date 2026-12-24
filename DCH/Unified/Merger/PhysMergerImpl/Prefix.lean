module

public import DCH.Unified.Merger.PhysMergerImpl.Combined
public import DCH.Unified.Merger.PhysMergerImpl.Gate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical


open MergerReplaceCycle (total scratch)

def replacePrefix (side : Bool) : Routine total 10 := gate ((changeBoth side).bank scratch)

variable {d d' : Directory} {dir phi : ℕ} {I : Inputs} {loc : LocatorTable}
    {side : Bool} {p : Point} {L : List Point} {s : Store total 10} {ads : List ℕ}
    {owned frame : Rows 10}

theorem Both.footprint {t : State} (a : Both d dir I loc phi side p L owned frame t) :
    ∃ live, t.heap = live ∪ frame ∧ live.Disjoint frame ∧
      live.keys.card + 3 = owned.keys.card + 3*L.length := by
  obtain ⟨g,rest,xs,other,ys,gf,gr,_,_,_,_,count,change⟩ := a
  have out : ∃ h, t.heap = h ∪ ((other ∪ g) ∪ frame) ∧ h.Disjoint ((other ∪ g) ∪ frame) ∧
      h.keys.card + 2 = rest.keys.card + 2*L.length := by
    rcases change with ⟨_,_,_,_,_,_,_,_,_,res,_,_,size,_⟩ | ⟨_,_,_,_,_,_,res,size,_⟩
    · exact ⟨_,res.heap,res.sep,size⟩
    exact ⟨_,res.heap,res.sep,size⟩
  obtain ⟨h,heap,dis,size⟩ := out
  obtain ⟨hg,hf⟩ := rows_disjoint_union_right.mp dis
  refine ⟨h ∪ (other ∪ g),heap.trans (rows_union_assoc ..).symm,rows_disjoint_union_left.mpr ⟨hf,gf⟩,?_⟩
  rw [rows_union_card hg]
  rw [rows_union_card gr] at count
  omega

/-- Execute both source and bypass splices from the three public input
ports. The linear scan term is kept separate from the local update cost. -/
theorem replacePrefix_runs (rep : PhysRep d dir I loc phi owned)
    (same : ∀ q ∈ I.points, d'.base q = d.base q) (edit : LegalReplace I side p L)
    (heap : s.heap = owned ∪ frame) (sep : owned.Disjoint frame)
    (stored : DirStored10 d' frame (I.points ∪ L.toFinset))
    (root : s.reg (low 9) = .ptr dir) (cur : s.reg (low 0) = .ptr (loc.locate p))
    (pkt : Packet10 d' frame (s.reg (low 1)) L ads) :
    ∃ t work, (replacePrefix side).Runs s t work (s.size+3*L.length) ∧
      t.reg (low 9) = .ptr dir ∧
      ((p ∈ L ∧ work = 11 ∧ t.heap = owned ∪ frame ∧
        PhysRep d' dir (I.replace side p L) loc phi owned ∧
        ReportPacket10 d' t.heap loc (t.reg (low 0)) (I.report (I.replace side p L)) []) ∨
       (p ∉ L ∧ work ≤ 20*(I.left.length+I.right.length)+71*L.length+182 ∧
        Both d' dir I loc phi side p L owned frame (t.base (R:=regs) (K:=scratch)) ∧
        ∃ live, t.heap = live ∪ frame ∧ live.Disjoint frame ∧
          live.keys.card + 3 = owned.keys.card + 3*L.length)) := by
  obtain ⟨u,go,hu,ptr,pack,kind⟩ := classify_runs (s:=s.base (R:=regs) (K:=scratch))
    rep same edit heap sep stored root cur pkt
  let ext := s.extra (R:=regs) (K:=scratch)
  have run := dispatchRoutine.bank_runs ext go
  unfold ext at run
  rw [Store.extend_base] at run
  have low' (t : State) (i : Fin regs) : (t.extend ext).reg (low i) = t.reg i := by
    simp [low,Store.extend]
  have entry : (s.base (R:=regs) (K:=scratch)).size = s.size := rfl
  have sz : (u.extend ext).size ≤ s.size := go.output_size
  rcases kind with ⟨kept,nil,zero,fixed⟩ | ⟨gone,flag,atp⟩
  · have eq : (u.extend ext).reg (low 0) = (u.extend ext).reg (low 2) := by
      rw [low',low',zero,nil]
    have halt := ifEq_true (Q:=(changeBoth side).bank scratch) eq (Routine.skip_runs _)
    refine ⟨_,11,(Routine.seq_runs (low 8) run halt).mono le_rfl (by omega),
      (low' u 9).trans ptr,.inl ⟨kept,rfl,hu.trans heap,fixed.symm ▸ rep.rep_congr_dir same,?_⟩⟩
    rw [fixed,show I.report I = [] by simp [Inputs.report,List.filter_eq_nil_iff]]
    exact (low' u 0).trans zero
  have ne : (u.extend ext).reg (low 0) ≠ (u.extend ext).reg (low 2) := by
    rw [low',low',atp,flag,show (s.base (R:=regs) (K:=scratch)).reg 0 = _ from cur]
    simp
  obtain ⟨v,change,top,post⟩ := changeBoth_runs rep same edit (hu.trans heap) sep stored ptr
    (atp.trans cur) (pack.symm ▸ pkt)
  have actual := ifEq_false (P:=Routine.skip total 10) ne ((changeBoth side).bank_runs ext change)
  have small : u.size ≤ s.size := go.output_size
  refine ⟨_,_,(Routine.seq_runs (low 8) run actual).mono le_rfl (by omega),
    (low' v 9).trans top,.inr ⟨gone,by omega,?_,post.footprint⟩⟩
  rw [Store.base_extend]
  exact post

end DCH.Unified.Merger.PhysMergerImpl
