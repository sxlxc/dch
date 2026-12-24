module

public import DCH.Hull.ChartGroupNativeInvoke
import Mathlib.Tactic

/-! Run every recorded fork, including the two merger creations
per pair, in a single fixed program. The queue remains traversable. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical


open Slot.Primary (Root Present)
open Merger.Physical (Extends)
open JoinDelete.Physical.JoinFork (twoLevels)
open Outer (Block)
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J L : Rows 9} {a b i : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {x y root : Cell} {xs ys zs : List Cell} {l r out : Block rep} {bs : List (Block rep)}

variable {s t : Work}

structure Changes (H J : Rows 9) (zs : List Cell) : Prop where
  keep : ∀i∈H,i∉zs.map Cell.addr → J.lookup i=H.lookup i
  links : ∀i row,H.lookup i=some row → ∃v,J.lookup i=some v ∧ v 0=row 0 ∧ v 2=row 2

theorem Changes.cons (p : Changes H J [x]) (q : Changes J L zs) :
    Changes H L (x::zs) := by
  refine ⟨?_,?_⟩
  · intro i hi miss
    simp only [List.map_cons,List.mem_cons,not_or] at miss
    have old := p.keep i hi (by simp [miss.1])
    have mem : i∈J := by rw [Finmap.mem_iff,old];exact Finmap.mem_iff.mp hi
    exact (q.keep i mem miss.2).trans old
  · intro i row rd
    obtain ⟨v,read_,link⟩ := p.links _ _ rd
    obtain ⟨w,hit,same⟩ := q.links _ _ read_
    exact ⟨w,hit,same.1.trans link.1,same.2.trans link.2⟩

theorem loop_runs (hs : Merger.Spec op rep φ C) (s : Work) {n : ℕ}
    (order : Evaluate (BlockState.primary hs) xs bs zs root out n)
    (ready : Ready d s.heap xs bs zs b)
    (ports : Ports s zs b) :
    ∃t,run.Runs s t (134*n) (s.size+3*n) ∧ Saved s t ∧ Changes s.heap t.heap zs ∧
      Value d t.heap root out := by
  induction order generalizing s with
  | done x v =>
    have done_ : run.Runs s s 1 s.size := Routine.while_done ports.done
    refine ⟨s,done_.mono (by decide) (Nat.le_add_right ..),⟨rfl,rfl⟩,
      ⟨fun _ _ _ => rfl,fun _ row rd => ⟨row,rd,rfl,rfl⟩⟩,?_⟩
    cases ready.stock with | cons hd _ => exact hd

  | @step x y xs a l r as more root out cost dis _ ih =>
    have active := ports.active ready.unused.1
    obtain ⟨u,call,next,cur,held,old,links⟩ := invoke_runs hs s ready ports dis
    obtain ⟨t,loop,back,changes,result⟩ := ih u next cur
    have update : Changes s.heap u.heap [fork a x y] :=
      ⟨fun i hi miss => old i hi (fun eq => miss (List.mem_singleton.mpr eq)),links⟩
    have full := Routine.while_step (reg:=11) active call loop
    refine ⟨t,full.mono (by omega) ?_,held.trans back,update.cons changes,result⟩
    have := call.output_size;omega

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
