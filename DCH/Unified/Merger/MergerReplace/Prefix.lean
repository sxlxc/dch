module

public import DCH.Unified.Merger.MergerReplace.Locate
public import DCH.Unified.Merger.MergerReplace.Dispatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplace
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step Item)
open Splitter (physSplitter firstPtr lastPtr OpenShape)
open scoped Classical


namespace Splice

def prefixRoutine (side : Bool) : Code := .seq 8 dispatchRoutine
  (ifEq 0 2 (Routine.skip regs 10) ((fromLocator side).bank 64))

/-- Run the physical source edit when the retiring coordinate is unique,
or return an empty report immediately for a retained coordinate.
The splice postcondition describes the heap before certificate repair. -/
theorem prefixRoutine_runs {s : State} {d d' : Directory} {dir phi : ℕ} {I : Inputs}
    {loc : LocatorTable} {h f : Rows 10} {side : Bool} {p : Point} {L : List Point}
    {ads : List ℕ} (rep : MergerRep d dir I loc phi h)
    (same : ∀ q ∈ I.points, d'.base q = d.base q) (edit : LegalReplace I side p L)
    (unique : p ∉ L → p ∉ I.side (!side))
    (heap : s.heap = h ∪ f) (sep : h.Disjoint f)
    (stored : DirStored10 d' f (I.points ∪ L.toFinset))
    (root : s.reg 9 = .ptr dir) (cur : s.reg 0 = .ptr (loc.locate p))
    (pkt : Packet10 d' f (s.reg 1) L ads) :
    ∃ t, (prefixRoutine side).Runs s t (46*L.length+54)
        (C*(1+I.left.length+I.right.length+L.length)+f.keys.card) ∧
      t.reg 9 = .ptr dir ∧
      ((p ∈ L ∧ t.heap = s.heap ∧ MergerRep d' dir (I.replace side p L) loc phi h ∧
        ReportPacket10 d' t.heap loc (t.reg 0) (I.report (I.replace side p L)) []) ∨
       (p ∉ L ∧ ∃ c : Cut, ∃ g xs, c.victim = loc.locate p ∧ c.Stored h ∧
        Result d' side L c h f g xs (t.base (R:=16) (K:=64)))) := by
  obtain ⟨u,go,hu,top,pack,kind⟩ := dispatch_runs rep same edit heap sep stored root cur pkt
  have bound : s.size + 2*L.length ≤ C*(1+I.left.length+I.right.length+L.length)+f.keys.card := by
    have a := rep.live_space
    have b := Nat.mul_le_mul_right L.length (show 2 ≤ C by unfold C;omega)
    rw [Store.size,heap,rows_union_card sep,Nat.mul_add C _ L.length]
    omega
  have sz := go.output_size
  rcases kind with ⟨m,z,nil,eq⟩ | ⟨m,z,ptr⟩
  · have halt := ifEq_true (Q:=(fromLocator side).bank 64) (nil.trans z.symm) (Routine.skip_runs u)
    refine ⟨u,(Routine.seq_runs 8 go halt).mono (by omega) (by omega),top,
      .inl ⟨m,hu,eq.symm ▸ rep.rep_congr_dir same,?_⟩⟩
    rw [eq,show I.report I = [] by simp [Inputs.report,List.filter_eq_nil_iff]]
    exact nil
  obtain ⟨v,c,g,xs,run,dir',e,a,res⟩ := fromLocator_runs (s:=u.base (R:=16) (K:=64))
    rep edit (unique m) (hu.trans heap) sep stored top (ptr.trans cur) (pack.symm ▸ pkt)
  let extra := u.extra (R:=16) (K:=64)
  let t : State := v.extend extra
  have bank := (fromLocator side).bank_runs extra run
  unfold extra at bank
  rw [Store.extend_base] at bank
  have ne : u.reg 0 ≠ u.reg 2 := by simp [ptr,cur,z]
  have low (i : Fin 16) : t.reg (Fin.castAdd 64 i) = v.reg i := by simp [t,Store.extend]
  have eq : t.base (R:=16) (K:=64) = v := by
    change Store.mk (fun i => t.reg (Fin.castAdd 64 i)) v.heap = v
    rw [funext low]
  refine ⟨t,(Routine.seq_runs 8 go (ifEq_false ne bank)).mono (by omega) ?_,
    (low 9).trans dir',.inr ⟨m,c,g,xs,e,a,eq.symm ▸ res⟩⟩
  change max s.size (max u.size (u.size+2*L.length)) ≤ _
  omega

end Splice

end DCH.Unified.Merger.MergerReplace
