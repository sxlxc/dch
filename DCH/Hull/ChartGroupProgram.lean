module

public import DCH.Hull.ChartGroupWork
import Mathlib.Tactic

/-! Compile a rank directly from its linked slots, reserving the
incoming block as the first leaf. The buffer is disjoint from the
caller and owns precisely the allocated cells. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical

open Arena (front)
open Kinetic.Tournament
variable {j h : ℕ} {m k z frame : Rows 6} {a b c : ℕ} {ids js : List ℕ}

variable {xs ys zs : List Cell} {x y : Cell} {s t : Mem} {u : Item}

variable {d : Slot.Table h} {xs' : List (Route h)} {r : Route h}
  {p : Slot.Payload} {roots : Route h → Slot.Payload}

def leaves (p : Slot.Payload) (roots : Route h → Slot.Payload) (rs : List (Route h)) :=
  Item.leaf p::rs.map (fun r => Item.leaf (roots r))

theorem program_runs (s : Mem) (here : s.reg 7=Slot.first d.addr xs')
    (chain : Slot.Chain d.addr s.heap xs') (get : Slot.Payload.Scattered roots d s.heap xs') :
    ∃t b xs zs root,program.Runs s t (45*xs'.length+38) (s.size+2*(xs'.length+1)) ∧
      Job s.heap t xs zs root b ∧ xs.map Cell.value=leaves (payload s) roots xs' ∧
      xs.length=xs'.length+1 ∧ zs.length=xs'.length := by
  obtain ⟨u,a,init_,buf,head,q⟩ := first_runs s here
  obtain ⟨v,b,ys,walk,all_,saved,end_,zero,data⟩ := importAll_runs u q buf chain get
  rw [List.singleton_append] at all_
  obtain ⟨t,c,zs,root,done,job⟩ := work_runs v all_ (saved.trans head) end_ zero
  have len : ys.length=xs'.length := by simpa using congrArg List.length data
  have both := Routine.seq_runs 11 (Routine.seq_runs 11 init_ walk) done
  refine ⟨t,c,_,zs,root,both.mono (by omega) ?_,job,?_,by simp [len],?_⟩
  · have := init_.output_size
    have := walk.output_size
    omega
  · rw [List.map_cons,data];rfl
  · simpa [len] using job.count

theorem Job.release {root} (job : Job frame t xs zs root a) :
    ∃v,release.Runs t v (8*zs.length+9) t.size ∧ v.heap=frame ∧
      ∀ r : Fin 8,v.reg (Arena.port r)=t.reg (Arena.port r) := by
  obtain ⟨v,run,same,ports⟩ := release_runs t job.buffer job.begin_ job.zero
  exact ⟨v,run.mono (by rw [List.length_append,←job.count];omega) le_rfl,same,ports⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group
