module
public import DCH.Unified.Merger.DisjointCoreCreate.MarkTable
public import DCH.Unified.Merger.MergerBands.Installed
public import DCH.Unified.Merger.MergerBands.Sound
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

open SymbolicCreate DisjointCoreCreate InitLane
namespace Slab

structure Source (vs : List Loc) (w : Renew.Window) (h : Heap) : Prop where
  lane : Cuts.path h vs
  simple : (vs.map Loc.point).Nodup
  caches : (vs.map Loc.cache).Nodup
  order : (w.result.2.flatMap Cuts.ends).Sublist (vs.map Loc.point)

def copyBank := Banks.feed Renew.routine Cuts.copy cOutFresh 1
def make := Routine.seq (Fin.castAdd 16 cGuard) copyBank (Renew.retire.bank 16)
def start (vs : List Loc) := Function.update (fun _ : Fin 16 => Word.nil) 0 (first vs)
def work (w : Renew.Window) (n : ℕ) :=
  (w.size+1)*Renew.clock+3+(64*n+11)+1+(4*w.size+14)

variable {vs : List Loc} {w : Renew.Window} {s : Renew.Machine} {f : Heap}

theorem make_runs (a : Renew.Ready s w f) (source : Source vs w f) :
    ∃ t, make.Runs (Banks.store s.reg (start vs) s.heap) t
      (work w vs.length) (s.size+2*w.size+2*vs.length) ∧
      Cuts.Copy f t.heap (t.reg (Banks.right CreateRegs 16 0)) vs w.result.2 := by
  obtain ⟨u,g,k,go,inst⟩ := Renew.routine_runs a
  obtain ⟨ads,_,_,_,bound,cut,_⟩ := inst.shortcuts
  have sub : HeapSub f u.heap := by rw [inst.heap];exact fun _ _ => TieBookWrapper.rightRead inst.sep
  let m := (⟨start vs,u.heap⟩ : Mem).put 1 (u.reg cOutFresh)
  obtain ⟨v,cp,copy⟩ := Cuts.copy_runs (s:=m) (Cuts.path_mono source.lane sub)
    rfl source.simple source.order cut
  have joined := Banks.feed_runs (b:=start vs) cOutFresh 1 go cp
  obtain ⟨b,cs,sp,rows,sym,own⟩ := copy.rows
  change Split v.heap b u.heap at sp
  have dis := sp.sep
  rw [inst.heap,rows_disjoint_union_right] at dis
  have heap : v.heap = g ∪ k ∪ (b ∪ f) := by
    rw [sp.eq,inst.heap,← rows_union_assoc,rows_union_comm dis.1,rows_union_assoc]
  obtain ⟨y,run,hp,_⟩ := Renew.release_runs (⟨u.reg,v.heap⟩ : Renew.Machine) inst.blocks heap
    (rows_disjoint_union_right.mpr ⟨rows_disjoint_comm dis.1,inst.sep⟩) (fun _ _ => rfl)
  rw [rows_union_card inst.apart] at run
  have call := (Renew.retire.bank_runs v.reg run)
  obtain ⟨_,_,_,_,lim,_⟩ := inst.guards
  have uSize := go.output_size
  have size : v.size ≤ u.size+2*vs.length := cp.output_size
  have budget : g.keys.card+k.keys.card ≤ w.size := by unfold Renew.Window.size;omega
  change (Renew.retire.bank 16).Runs (Banks.store u.reg v.reg v.heap) _
    (4*(g.keys.card+k.keys.card)+7*2) v.size at call
  refine ⟨_,(Routine.seq_runs _ joined call).mono (by unfold work;omega) ?_,b,cs,⟨hp,dis.2⟩,?_,sym,own⟩
  · change max (max _ (max u.size (u.size+2*vs.length))) v.size ≤ _
    omega
  change Cuts.Tape b ((Banks.store y.reg v.reg y.heap).reg (Banks.right CreateRegs 16 0)) cs
  rw [Banks.right_reg];exact rows

theorem trace {cs : List Cut} (a : Source vs w f)
    (own : ∀ c ∈ cs, Cuts.OnLane vs c) (sym : cs.map Cut.symbolic = w.result.2) :
    ∃ ws, Mark.Trace false vs cs ws := by
  have sub := a.order
  rw [← sym,List.flatMap_map] at sub
  have eq : (cs.flatMap Mark.ends).map Loc.point = cs.flatMap (fun c => Cuts.ends c.symbolic) := by
    clear sub own sym
    induction cs with
    | nil => rfl
    | cons c cs ih => exact congrArg (c.left.point :: c.right.point :: ·) ih
  rw [← eq] at sub
  apply Mark.trace a.simple _ (by simp)
  rw [show Mark.pending false cs = cs.flatMap Mark.ends by cases cs <;> rfl]
  exact sub

end Slab
end DCH.Unified.Merger.DisjointCoreBack
