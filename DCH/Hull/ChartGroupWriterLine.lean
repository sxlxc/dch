module

public import DCH.Hull.ChartGroupWriterFetch
import Mathlib.Tactic

/-! Prepend a registry handle and advance the forward cursor while retaining all caller records. -/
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

theorem Held.push (ok : ∀r : Reg,r≠7 → r≠15 → t.reg r=s.reg r) : Held s t :=
  fun i lo hi _ => ok i (fun eq => by subst i;revert lo;decide) (fun eq => by subst i;revert hi;decide)

theorem mark_held (s : Work) : Held s (marked (s.put 0 (s.reg 7))) := by
  intro i lo hi ne
  have diff (r : Reg) (h : r.val < 8) : i≠r := fun eq => Nat.not_lt_of_ge lo (eq.symm ▸ h)
  simp [marked,Store.put,Function.update_of_ne ne,Function.update_of_ne (diff 6 (by decide)),
    Function.update_of_ne (diff 0 (by decide))]

theorem line_runs (s : Work) (space : Buffer A s m frame)
    (input : PointsOn A c m (s.reg 5) (p::ps)) (old : LineStack c (mask m A) (s.reg 0) ids) :
    ∃t k,line.Runs s t 33 (s.size+1) ∧ Buffer A t k frame ∧ Preserves m k ∧ Held s t ∧
      Guard t ∧ PointsOn A c k (t.reg 5) ps ∧ LineStack c (mask k A) (t.reg 0) (c.tag p::ids) := by
  obtain ⟨u,read_,room,same,addr,live,rest,held⟩ := fetch_runs s space input
  obtain ⟨v,k,i,row,run,ok,ext,ptr,rd,part,keep⟩ := protected_push u room
  let t := marked (v.put 0 (v.reg 7))
  have ev : stack.exec v=some t := by
    simp [stack,assign,Script.exec,Atom.exec,Assignment.eval,mark_exec,t]
  have full := Routine.seq_runs 0 read_ (Routine.seq_runs 0 run (stack.sound 0 ev).1)
  have a : row 0=s.reg 0 := (part 0).trans same
  have b : row 1=.ptr (c.registry.nodes.address (.line (c.tag p))) := (part 1).trans addr
  have entry : LineStack c (mask k A) (row 0) ids := by rw [a];exact stack_more old (restrict A ext)
  refine ⟨t,k,full.mono le_rfl ?_,⟨ok.heap,ok.apart,ok.release,ok.live⟩,ext,
    held.trans ((Held.push keep).trans (mark_held v)),marked_guard _,?_,_,_,ptr,rd,live,b,entry⟩
  · have := read_.output_size;have := run.output_size;omega
  · change PointsOn A c k (v.reg 5) ps
    rw [keep 5 (by decide) (by decide)];exact rest.more ext

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
