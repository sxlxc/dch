module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Producer
import all DCH.Unified.Merger.PhysMergerFinal.Resume
import all DCH.Unified.Merger.PhysMergerFinal.Edit
import Mathlib.Tactic

/-! The stronger invariant is maintained inside the padded merger.
Public callers continue to use the original merger and hull interfaces. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical

open StaticCore
open TieBookWrapper (DisjointPaddedMerger)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace StrongRepair
variable {P : Invariant} (a : StrongRepair P)

def program (flip side : Bool) :=
  Routine.seq (Fin.castAdd a.extra (Start.editArg 19)) (Remembered.program a.save)
    (Routine.seq (Fin.castAdd a.extra (Start.editArg 19)) (a.observer.program flip side)
      (a.code flip side))

theorem room : R_core ≤ Start.Probe.TableWidth + a.extra := Start.editRoom.trans (Nat.le_add_right ..)

abbrev price := SpineRepair.allowance (Start.editRate+7+a.observer.time) Start.editSpace a.C

private theorem account {time space cost n m w k j stamp : ℕ}
    (paid : w + j ≤ k + cost * (1+n+m)) :
    5+1+(time*(1+n)+1+stamp+1+w)+j ≤ k+SpineRepair.allowance (time+7+stamp) space cost * (1+n+m) := by
  have cap := SpineRepair.work (time:=time+7+stamp) (space:=space) paid
  rw [Nat.add_mul,Nat.add_mul] at cap
  have le : stamp ≤ stamp * (1+n) := Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem edit {D root I K u k h J G side p xs flip f}
    {s : Store (Start.Probe.TableWidth + a.extra) 10}
    (fund : Funded P D root I K u k h)
    (legal : PerturbedEdit I K side p xs J G flip)
    (sp : Split s.heap h f)
    (ptr : s.reg (Fin.castAdd a.extra (Start.editArg 0)) = .ptr (u p))
    (top : s.reg (Fin.castAdd a.extra (Start.editArg 9)) = .ptr root)
    (dir : DirStored10 D f (I.points ∪ xs.toFinset))
    (pkt : Supplied D f (s.reg (Fin.castAdd a.extra (Start.editArg 1))) flip xs) :
    ∃ t u' k' h' w, (a.program flip side).Runs s t w (a.price * (volume I+xs.length)+f.keys.card) ∧
      t.reg (Fin.castAdd a.extra (Start.editArg 9)) = .ptr root ∧
      Funded P D root J G u' k' h' ∧
      Output flip D I J G p u' t.heap h' f (t.reg (Fin.castAdd a.extra (Start.editArg 0))) ∧
      (∀ q ∈ I.visible, q ≠ p → u' q = u q) ∧
      w + k' ≤ k + a.price * units I J xs := by
  obtain ⟨x,init⟩ := fund.layout
  have rep := init.strong
  obtain ⟨scratch,opening,memo⟩ := Remembered.runs a.save rep.rep legal sp ptr top
  obtain ⟨y,mid,out,job,_,_,run,post,record,bits,built,same,_,trace,front⟩ :=
    Start.beginAudited_runs_at (s:=s.base) rep.ready init.graph legal sp ptr top dir pkt
  obtain ⟨observed,first,preserved,seen⟩ := a.observer.run (D:=D) (k:=charge I x) (job:=job) trace
    (by rw [same];exact ⟨init.extra,init.graph.view p⟩) legal built sp ptr front memo
  obtain ⟨t,v,j,g,w,finish,rootAt,after,result,keep,paid⟩ :=
    a.runs (s:=Start.initialState s.base) rep legal sp ptr top dir pkt run job built
      (by rw [same];exact ⟨init.extra,init.graph⟩) post y record bits observed preserved seen
  rw [same,←init.amount] at paid
  have both := Routine.seq_runs (Fin.castAdd a.extra (Start.editArg 19)) first finish
  have whole := Routine.seq_runs (Fin.castAdd a.extra (Start.editArg 19)) opening both
  have mem := SpineRepair.memory (time:=Start.editRate+7+a.observer.time) (space:=Start.editSpace)
    (cost:=a.C) (n:=volume I+xs.length) (f:=f.keys.card)
  exact ⟨t,v,j,g,_,whole.mono le_rfl
    (max_le ((first.input_size.trans (le_max_left ..)).trans mem) mem),rootAt,after,
    result,keep,account (time:=Start.editRate) (stamp:=a.observer.time) (space:=Start.editSpace) paid⟩

def core : DisjointPaddedMerger :=
  let C := max (max (C_spine_create+P.pricing.deposit) C_spine) (a.price * 2)
  have twice : a.price * 2 ≤ C := le_max_right ..
  have bound : a.price ≤ C := (Nat.le_mul_of_pos_right _ (by decide : 0 < 2)).trans twice
  have allow : max (C_spine_create+P.pricing.deposit) C_spine ≤ C := le_max_left ..
  have enough := (le_max_right _ _).trans allow
  let facts := repObligations enough
  { regs := Start.Probe.TableWidth + a.extra
    hregs := hregs.trans a.room
    C := C
    hC := hC_spine.trans_le enough
    createCore := liftCreate a.room
    flipCore := a.program true
    replaceCore := a.program false
    reclaimCore := liftReclaim a.room
    CoreRep := Funded P
    root_mem := fun state => facts.root_mem state.rep
    live_space := fun state => facts.live_space state.rep
    base_disjoint := fun state => facts.base_disjoint state.rep
    locator_base := fun state => facts.locator_base state.rep
    inj_loc := fun state => facts.inj_loc state.rep
    closed_ptrs := fun state => facts.closed_ptrs state.rep
    rep_congr_dir := fun state same => state.change same
    createCore_runs := createFunded_runs P a.room allow
    reclaimCore_runs := fun s f state => reclaimCore_lifted_runs a.room enough s f state.rep
    flipCore_runs := by
      intro D root I K u k h side p s f rep legal flags vis left right win heap sep dir top ptr
      have domain : I.points ∪ [p].toFinset = I.points :=
        Finset.union_eq_left.mpr (by simpa using Tie.visible_point vis)
      have stored : DirStored10 D f (I.points ∪ [p].toFinset) := domain.symm ▸ dir
      obtain ⟨t,v,j,g,w,run,rootAt,rep',out,keep,paid⟩ :=
        a.edit (s:=s) rep (.flip legal flags vis left right win) ⟨heap,sep⟩ ptr top stored
          (fun bad => Bool.noConfusion bad)
      simp only [Output, ite_true] at out
      rw [flipUnits] at paid
      exact ⟨t,v,j,g,w,run.mono le_rfl (Nat.add_le_add_right (DCH.Unified.flip_space twice I p) _),
        out.1,out.2.1,rootAt,out.2.2,rep',keep,paid.trans (Nat.add_le_add_left twice _)⟩
    replaceCore_runs := by
      intro D root I H u k h side p xs s f ids K rep legal flags edit gone _ heap sep dir top ptr pkt _
      obtain ⟨t,v,j,g,w,run,rootAt,rep',out,keep,paid⟩ :=
        a.edit (s:=s) rep (.replace legal flags edit gone) ⟨heap,sep⟩ ptr top dir
          (supplied_replace dir pkt)
      exact ⟨t,v,j,g,w,run.mono le_rfl (Nat.add_le_add_right (Nat.mul_le_mul_right _ bound) _),
        rootAt,rep',out,keep,paid.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ bound) _)⟩ }

def merger : PhysMerger := TieBookWrapper.physMerger_of_core a.core

end StrongRepair

end DCH.Unified.Merger.PhysMergerFinal.Finish
