module

public import DCH.Hull.ChartGroupWriterEmit
import Mathlib.Tactic

/-! All publication packets in one loop with a joint work, peak and release-list guarantee. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
open PointerMachine HeapFrame Parametric Kinetic IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Slot.Primary (Reg Work Program)
open BucketMemory.Native.Historical (Preserves SideAt)
open Sentinels.Symbolic.RecordKeys (Row Key)
open Buckets (Config PairAt)
open scoped Classical

open Buckets.PairPage (mask mask_keep)
variable {A : Finset ℕ}
variable {m k frame z : Rows 6} {s t u : Work} {d : JoinDelete.Physical.Directory}
  {H : Rows 9} {mate : ℕ → ℕ} {i j a b : ℕ} {v : Fin 6 → Word} {c : Config} {fb : Row}
  {p r : Point} {ps xs ys : List Point} {w w' : Word} {ids : List ℕ} {xs' : List ℕ}

open Outer.Catalog (SCall)
variable {ch : Native.Change} {changes : List Native.Change} {calls rest : List SCall}
  {h : ℕ}


theorem issue_runs (s : Bank) (room : Buffer A (core s) m frame)
    (ctx : Context c (mask m A) fb h s) (pos : 0<h)
    (src : InboxOn A c m (s.reg 21) (ch::changes)) (ready : Ready c (mask m A) fb (s.reg 22) calls) :
    ∃t k,issue.Runs s t (189*volume ch) (s.size+5*volume ch) ∧ Buffer A (core t) k frame ∧
      Preserves m k ∧ Context c (mask k A) fb h t ∧ InboxOn A c k (t.reg 21) changes ∧
      another.target t=some (decide (t.reg 21≠.nil)) ∧
      Ready c (mask k A) fb (t.reg 22) (Native.asCall h c.tag ch::calls) := by
  obtain ⟨u,y,read_,mid,ext,entry,tail,same,packet⟩ := readCommand_runs s room ctx pos src
  rw [←same] at ready
  obtain ⟨t,k,put,out,more,end_,cursor,guard_,top⟩ :=
    emitCommand_runs u mid entry (ready.more ext) packet
  have full := Routine.seq_runs 0 read_ put
  have := read_.output_size
  unfold volume
  rw [←cursor] at tail
  exact ⟨_,_,full.mono (by omega) (by omega),out,preserve ext more,end_,tail.more more,guard_,top⟩

theorem writeQueue_runs (s : Bank) (room : Buffer A (core s) m frame)
    (ctx : Context c (mask m A) fb h s) (pos : 0<h)
    (test_ : another.target s=some (decide (s.reg 21≠.nil)))
    (src : InboxOn A c m (s.reg 21) changes) (ready : Ready c (mask m A) fb (s.reg 22) calls) :
    let n := (changes.map volume).sum
    ∃t k,writeQueue.Runs s t (191*n+1) (s.size+5*n) ∧ Buffer A (core t) k frame ∧
      Preserves m k ∧ Ready c (mask k A) fb (t.reg 22) ((changes.map (Native.asCall h c.tag)).reverse++calls) := by
  induction changes generalizing s m calls with
  | nil =>
    have stop : another.target s=some false := by
      rw [test_,show s.reg 21=.nil from src];rfl
    exact ⟨s,m,Routine.while_done stop,room,fun _ _ hit => hit,ready⟩
  | cons x xs ih =>
    have yes : another.target s=some true := by
      obtain ⟨_,_,ptr,_⟩ := src
      rw [test_,ptr];rfl
    obtain ⟨u,y,step_,mid,ext,ent,tail,guard_,data⟩ := issue_runs s room ctx pos src ready
    obtain ⟨t,k,rest,finish,more,final_⟩ := ih u mid ent guard_ tail data
    have both := Routine.while_step (reg:=0) yes step_ rest
    have := step_.output_size
    have pos_ : 0<volume x := Nat.succ_pos _
    simp only [List.map_cons,List.sum_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ⟨_,_,both.mono (by omega) (by omega),finish,preserve ext more,final_⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
