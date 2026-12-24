module
public import DCH.Unified.Merger.DisjointCoreCreate.CutPartition
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open SymbolicCreate
open TieBookWrapper (Split)
namespace Cuts

def reset : Micro := .seq (.clear 2) (.clear 4)
def copy : TieBookWrapper.Code := .seq 8 (reset.toRoutine 8) (.seq 8 loop reverse)

structure Copy (f g : Heap) (w : Word) (vs : List Loc) (cs : List SymShortcut) : Prop where
  rows : ∃ h out, Split g h f ∧ Tape h w out ∧ out.map Cut.symbolic = cs ∧
    ∀ c ∈ out, OnLane vs c

variable {s : Mem} {g f : Heap} {vs : List Loc} {cs : List SymShortcut} {ads : List ℕ}
  {w : Word}

theorem limit (sub : (cs.flatMap ends).Sublist (vs.map Loc.point)) :
    cs.length ≤ vs.length := by
  have eq : (cs.flatMap ends).length = 2*cs.length := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      have h : (cs.flatMap ends).Sublist (vs.map Loc.point) :=
        (List.sublist_append_right _ _).trans sub
      rw [List.flatMap_cons,List.length_append,ih h,List.length_cons]
      change 2+_ = _
      omega
  have := sub.length_le
  rw [eq,List.length_map] at this;omega

theorem copy_runs (src : path s.heap vs) (head : s.reg 0 = first vs)
    (nd : (vs.map Loc.point).Nodup) (sub : (cs.flatMap ends).Sublist (vs.map Loc.point))
    (list : SymShortcutList s.heap (s.reg 1) cs ads) :
    ∃ t, copy.Runs s t (64*vs.length+11) (s.size+2*vs.length) ∧
      Copy s.heap t.heap (t.reg 0) vs cs := by
  let y := (s.put 2 .nil).put 4 .nil
  have first_ : (reset.toRoutine 8).Runs s y 3 s.size := (Step.sound _ _ rfl).1
  have part : Split y.heap ∅ s.heap := ⟨Finmap.empty_union.symm,TieBookWrapper.emptySep _⟩
  have empty : Tape ∅ (y.reg 2) [] true := ⟨by simp,by simp,by simp,rfl,by simp [backs],by simp⟩
  obtain ⟨z,g,out,run,x,a,e,data⟩ := loop_runs part src head nd rfl sub list empty
  rw [List.append_nil] at a
  obtain ⟨t,h,rev,p,tape⟩ := reverse_runs x a
  rw [List.reverse_reverse] at tape
  have l := congrArg List.length e
  rw [List.length_map] at l
  rw [List.length_reverse,l] at rev
  have size : z.size ≤ s.size+3*cs.length := run.output_size
  have eq : y.size = s.size := rfl
  have le := sub.length_le
  have count : (cs.flatMap ends).length = 2*cs.length := by
    clear * - cs
    induction cs with
    | nil => rfl
    | cons c cs ih => simp [ends] at ih ⊢;omega
  rw [count,List.length_map] at le
  exact ⟨_,(Routine.seq_runs 8 first_ (Routine.seq_runs 8 run rev)).mono
    (by omega) (by omega),⟨h,out,p,tape,e,data⟩⟩

theorem Copy.resident (copy_ : Copy f g w vs cs) (_src : path f vs) :
    ∃ h out, Split g h f ∧ Tape h w out ∧ out.map Cut.symbolic = cs ∧ shortcuts.owns w h ∧
      (∀ i (hi : i < out.length), OnLane vs out[i] ∧
        h.lookup out[i].addr = some (cutRow out[i] (prev (out.map Cut.addr) i) (next (out.map Cut.addr) i))) ∧
      SymShortcutList g (front (out.map Cut.addr)) (out.map Cut.symbolic) (out.map Cut.addr) := by
  obtain ⟨h,out,x,a,e,data⟩ := copy_.rows
  have l := build_links a.links a.rows
  refine ⟨_,_,x,a,e,a.owned 31,
    fun i hi => ⟨data _ (List.getElem_mem hi),l.atIndex _ hi⟩,l.chain (fun _ _ => x.read) ?_⟩
  exact fun c m => ⟨Cut.tagged (x.read (a.points c m).1),Cut.tagged (x.read (a.points c m).2)⟩

end Cuts
end DCH.Unified.Merger.DisjointCoreCreate
