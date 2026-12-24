module
public import DCH.Unified.Merger.SpineCore.CrossEnds
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Cross
open Overlay Historical Seeding Axis DisjointCoreFront
open Set
variable {S T : Finset Point} {G K : Finset Shortcut} {τ : Params} {A I : Inputs}
  {x : Data} {g base h f : Heap} {r : ℕ} {tab : IncidentTable}
  {d : Bool} {c : Columns} {z : SiteData} {o : OwnerRec}

def fromLine (high : Bool) (l : Line) := if high then l.a else l.b
def sourceOf (high : Bool) (z : SiteData) :=
  let b := Pin.edge high z
  if b.kind = .equality then b.line.map (fromLine high) else none
def slot (high : Bool) (u : IncidentRec) := if high then u.sourceLeft else u.sourceRight
def target (tab : IncidentTable) (high : Bool) (z : SiteData) :=
  (sourceOf high z).bind fun v => slot high (tab v)

theorem source_mem (live : LiveGraph x r base g tab) (mz : z ∈ spine x)
    {high : Bool} {v : Loc} (e : sourceOf high z = some v) : v ∈ x.all := by
  unfold sourceOf at e
  dsimp only at e
  split at e
  · obtain ⟨line,ml,rfl⟩ := Option.map_eq_some_iff.mp e
    have ac := Compare.access live (blank _ _) (TieBookWrapper.Split.mk Finmap.union_empty.symm
      (rows_disjoint_comm (TieBookWrapper.emptySep _)))
    obtain ⟨_,a,b,_⟩ := (ac.bound z ((spine_scan x).sub mz) _
      (by cases high <;> simp [Pin.edge])).2.2 line ml
    cases high <;> assumption
  contradiction

theorem slots (live : LiveGraph x r base g tab) (high : Bool) (v) (mv : v ∈ x.all) :
    (slot high (tab v)).toFinset = (bySource x v (!high)).image OwnerRec.addr := by
  cases high
  · exact (live.owners v mv).after
  exact (live.owners v mv).before

theorem target_iff {n : Name} (live : LiveGraph x r base g tab) (l : Logical x I ∅ n)
    (mz : z ∈ spine x) (mo : o ∈ owners x) (high : Bool) :
    target tab high z = some o.addr ↔ sourceOf high z = some (o.src (!high)) := by
  obtain ⟨s,ms,own⟩ := List.mem_filterMap.mp (show o ∈ owners x from mo)
  have src := (owner_access live.graph ms own).2.2 (!high)
  unfold target
  cases e : sourceOf high z with
  | none => simp
  | some v =>
    simp only [Option.bind_some,Option.some.injEq]
    constructor
    · intro hit
      have m := source_mem live mz e
      have mem : o.addr ∈ (slot high (tab v)).toFinset := by simp [hit]
      rw [slots live high v m] at mem
      obtain ⟨q,mq,eq⟩ := Finset.mem_image.mp mem
      obtain ⟨a,b⟩ := Finset.mem_filter.mp mq
      have same := owner_injective live.graph l (List.mem_toFinset.mp a) mo eq
      exact b.symm.trans (congrArg (fun u => u.src (!high)) same)
    intro eq
    subst v
    have mem : o.addr ∈ (slot high (tab (o.src (!high)))).toFinset := by
      rw [slots live high _ src]
      exact Finset.mem_image.mpr ⟨o,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr mo,rfl⟩,rfl⟩
    simpa [Option.mem_def] using mem

end Cross

end DCH.Unified.Merger.SpineCore.Init
