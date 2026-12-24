module
public import DCH.Unified.Merger.DisjointCoreCreate.CopyCuts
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
open TieBookWrapper (Split volume)
open Bands (Port slot pin Keeps Generated)
namespace Cuts

def lanePort (b : Bool) : Port := if b then 1 else 0
def dest (b : Bool) : Port := if b then 7 else 6

def install (b : Bool) := Bands.pass (lift copy) (lanePort b) 15 0 0 16 17
def clear (b : Bool) : Bands.Code := .seq (pin 8) Bands.release (rCopy (pin 16) (pin (dest b)))

variable {s t : Bank} {I : Inputs} {f : Heap} {vs : List Loc} {b : Bool}

theorem install_runs (a : Generated I (!b) f s) (src : path f vs)
    (cur : slot s (lanePort b) = first vs) (nd : (vs.map Loc.point).Nodup)
    (sub : ((cutPlan I b).flatMap ends).Sublist (vs.map Loc.point)) :
    ∃ t, (install b).Runs s t (64*vs.length+11+8) (s.size+2*vs.length) ∧
      Copy s.heap t.heap (slot t 16) vs (cutPlan I b) ∧ Keeps s t 16 := by
  apply Bands.pass_runs (Post:=fun h w _ => Copy s.heap h w vs (cutPlan I b))
    (by decide) (by omega)
  intro x hp l r
  obtain ⟨ads,cs⟩ := a.cuts
  rw [Bool.not_not,← hp,← r] at cs
  obtain ⟨y,go,out⟩ := copy_runs (by rw [hp];exact path_mono src a.sub) (l.trans cur) nd sub cs
  have size : x.size = s.size := by rw [Store.size,hp];rfl
  rw [hp] at out
  rw [size] at go
  exact ⟨_,bank go,out⟩

theorem clear_runs (a : Generated I (!b) f s) (k : Keeps s t 16)
    (cp : Copy s.heap t.heap (slot t 16) vs (cutPlan I b)) :
    ∃ v j, (clear b).Runs t v (j+2) t.size ∧
      Copy f v.heap (slot v (dest b)) vs (cutPlan I b) ∧
      (∀ i, i ≠ dest b → slot v i = slot t i) ∧ j+7*f.keys.card ≤ 7*t.size+42 := by
  obtain ⟨g,out,x,rows,eq,own⟩ := cp.rows
  have piles := a.piles
  have same : (slot t 15, (2 : Fin 10))::Bands.tempHeads t =
      (slot s 15,2)::Bands.tempHeads s := by
    simp only [Bands.tempHeads,MergerInit.heads,Bands.temps,List.map_cons,List.map_nil]
    rw [k 15 (by decide),k 13 (by decide),k 14 (by decide),k 11 (by decide),
      k 12 (by decide),k 9 (by decide),k 10 (by decide)]
  rw [← same] at piles
  obtain ⟨u,j,run,hp,keep,cost⟩ := Bands.release_framed piles x rfl
  have sep : g.Disjoint f := by
    intro i m n
    obtain ⟨r,h⟩ := Finmap.mem_iff.mp n
    exact x.sep i m (Finmap.mem_of_lookup_eq_some (a.sub _ _ h))
  have sz := run.output_size
  have ptr : slot (u.put (pin (dest b)) (slot u 16)) (dest b) = slot t 16 :=
    by apply Eq.trans _ (keep 16);exact Function.update_self ..
  refine ⟨_,j,(Routine.seq_runs (pin 8) run (rCopy_runs u (pin 16) (pin (dest b)))).mono
    le_rfl (max_le le_rfl sz),⟨g,out,⟨hp,sep⟩,ptr.symm ▸ rows,eq,own⟩,?_,?_⟩
  · intro i ne
    have inj : Function.Injective pin := fun _ _ e => Fin.ext (congrArg (@Fin.val R_core) e)
    exact (Function.update_of_ne (inj.ne ne) ..).trans (keep i)
  rw [rows_union_card sep] at cost
  omega

end Cuts
end DCH.Unified.Merger.DisjointCoreCreate
