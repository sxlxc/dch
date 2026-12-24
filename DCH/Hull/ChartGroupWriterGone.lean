module

public import DCH.Hull.ChartGroupWriterLine
import Mathlib.Tactic

/-! Build exactly the reversed retirement stack consumed by the bucket updater. Empty stacks allocate nothing. -/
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

open Buckets.Packet (LineStack)

theorem lines_runs (s : Work) (space : Buffer A s m frame) (test_ : Guard s)
    (input : PointsOn A c m (s.reg 5) ps) (old : LineStack c (mask m A) (s.reg 0) ids) :
    ∃t k,lines.Runs s t (35*ps.length+1) (s.size+ps.length) ∧ Buffer A t k frame ∧
      Preserves m k ∧ Held s t ∧ LineStack c (mask k A) (t.reg 0) ((ps.map c.tag).reverse++ids) := by
  induction ps generalizing m s ids with
  | nil =>
    have done_ : test.target s=some false := by
      rw [test_,show s.reg 5=.nil from input];rfl
    exact ⟨s,m,Routine.while_done done_,space,fun _ _ rd => rd,fun _ _ _ _ => rfl,old⟩
  | cons p ps ih =>
    have go : test.target s=some true := by
      obtain ⟨_,_,_,_,_,ptr,_⟩ := input
      rw [test_,ptr];rfl
    obtain ⟨u,y,run,mid,ext,held,next,rest,top⟩ := line_runs s space input old
    obtain ⟨t,k,loop,end_,more,kept,out⟩ := ih u mid next rest top
    have full := Routine.while_step (reg:=0) go run loop
    have := run.output_size
    simp only [List.length_cons,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ⟨t,k,full.mono (by omega) (by omega),end_,preserve ext more,held.trans kept,out⟩

def initial : Slot.Primary.Text := .seq (assign (.clear 0)) mark
def gone : Program := .seq 0 (initial.code 0) lines

theorem gone_runs (s : Work) (space : Buffer A s m frame)
    (input : PointsOn A c m (s.reg 5) ps) :
    ∃t k,gone.Runs s t (35*ps.length+8) (s.size+ps.length) ∧ Buffer A t k frame ∧
      Preserves m k ∧ Held s t ∧ LineStack c (mask k A) (t.reg 0) (ps.map c.tag).reverse := by
  let u := marked (s.put 0 .nil)
  have ev : initial.exec s=some u := by
    simp [initial,assign,Script.exec,Atom.exec,Assignment.eval,mark_exec,u]
  have keep : Held s u := by
    intro i lo hi ne
    have diff (r : Reg) (h : r.val < 8) : i≠r := fun eq => Nat.not_lt_of_ge lo (eq.symm ▸ h)
    simp [u,marked,Store.put,Function.update_of_ne ne,Function.update_of_ne (diff 6 (by decide)),
      Function.update_of_ne (diff 0 (by decide))]
  obtain ⟨t,k,loop,end_,ext,held,out⟩ := lines_runs (ids:=[]) u
    ⟨space.heap,space.apart,space.release,space.live⟩ (marked_guard _) input rfl
  rw [List.append_nil] at out
  have full := Routine.seq_runs 0 (initial.sound 0 ev).1 loop
  exact ⟨t,k,full.mono (by rw [show initial.cost=6 from rfl];omega)
    (max_le (Nat.le_add_right ..) le_rfl),end_,ext,keep.trans held,out⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
