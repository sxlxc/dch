module
public import DCH.Unified.Merger.SpineFront.WashFrame
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

namespace Sweep
open ArchivePath Crossing
open FingerTree24Mut (Step)
variable {x : Data} {tab : IncidentTable} {s t : State} {h g k f : Heap}
  {p v : Loc} {flip : Bool} {z : SiteData} {q : Port} {high hit : Bool}

abbrev R := (140 + R_win) + 124
def sinks : List Port := [24,25,26,27,28,29,78,79,80,81,82,83,84,85,86,87,
    96,97,98,99,100,101,102,103,104,105,114,115,120,121]
def sources : List (Fin R) :=
  Crossing.slots.map extraPort ++ Extract.cells.map (fun i => arg (Fin.castAdd 16 i))

def copyTo : List Port → List (Fin R) → Step R 10
  | j :: js, i :: is => .seq (copyTo js is) (.copy i (extraPort j))
  | _, _ => .skip

def fill : Step R 10 := .seq (.clear (extraPort 0)) (.seq (.clear (extraPort 122))
  (.seq (.clear (extraPort 123)) (copyTo sinks sources)))

variable {u : FrontMem} {js : List Port} {is : List (Fin R)}

theorem copy_exec (len : js.length = is.length) (nd : js.Nodup)
    (off : ∀ j ∈ js, extraPort j ∉ is) :
    ∃ v, (copyTo js is).exec u = some v ∧ v.heap = u.heap ∧
      (∀ i, i ∉ js.map extraPort → v.reg i = u.reg i) ∧ js.map (extraState v).reg = is.map u.reg := by
  induction js generalizing is with
  | nil =>
    obtain rfl : is = [] := by simpa using len.symm
    exact ⟨u,rfl,rfl,fun _ _ => rfl,rfl⟩
  | cons j js ih =>
    cases is with
    | nil => simp at len
    | cons i is =>
      obtain ⟨v,run,hp,keep,eq⟩ := ih (is:=is) (by simpa using len) (List.nodup_cons.mp nd).2
        (fun k m n => off _ (.tail _ m) (.tail _ n))
      have save : v.reg i = u.reg i := keep i (by
        rintro mem
        obtain ⟨k,m,rfl⟩ := List.mem_map.mp mem
        exact off k (.tail _ m) List.mem_cons_self)
      let w := v.put (extraPort j) (v.reg i)
      refine ⟨w,by rw [copyTo,Step.exec,run];rfl,hp,?_,?_⟩
      · intro k m
        simp at m
        exact (Function.update_of_ne m.1 ..).trans (keep k (by simpa using m.2))
      rw [List.map_cons,List.map_cons,←eq,←save]
      apply congrArg₂ List.cons
      · exact Function.update_self ..
      apply List.map_congr_left
      intro k m
      exact Function.update_of_ne (extraPort.injective.ne (fun e : k = j => (List.nodup_cons.mp nd).1
        (e ▸ m))) ..

theorem outside_src {j} (mj : j ∈ sinks ∨ j ∈ ([0,122,123] : List Port)) : extraPort j ∉ sources := by
  intro m
  rcases List.mem_append.mp m with m|m
  · obtain ⟨i,mi,eq⟩ := List.mem_map.mp m
    obtain rfl := extraPort.injective eq
    exact (show ∀ i ∈ Crossing.slots, ¬(i ∈ sinks ∨ i ∈ ([0,122,123] : List Port))
      by decide) _ mi mj
  obtain ⟨i,_,e⟩ := List.mem_map.mp m
  exact extra_off _ j e

end Sweep

end DCH.Unified.Merger.SpineFront
