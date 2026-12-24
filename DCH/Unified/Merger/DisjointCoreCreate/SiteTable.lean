module
public import DCH.Unified.Merger.DisjointCoreCreate.SiteSide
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

open Archive SymbolicCreate Bridge
open TieBookWrapper (Split rightRead)
namespace Log

abbrev Lists := Bool → List SiteData
def edges (L : Lists) := pairs (L false) ++ pairs (L true)

def Tables (I : Inputs) (x : Data) (f : Heap) (s : Bank) (L : Lists) :=
  ∀ d, ∃ g k, Split s.heap g (k ∪ f) ∧ k.Disjoint f ∧
    Side I x d g (Find.head s d) (L d) ∧ Side I x (!d) k (Find.head s (!d)) (L (!d))

variable {x : Data} {I : Inputs} {d : Bool} {f g k : Heap} {s t : Bank}
  {L : Lists} {l r : List SiteData}

theorem table (sp : Split s.heap g (k ∪ f)) (sep : k.Disjoint f)
    (a : Side I x d g (Find.head s d) (L d))
    (b : Side I x (!d) k (Find.head s (!d)) (L (!d))) : Tables I x f s L := by
  intro e
  by_cases eq : e = d
  · subst e;exact ⟨g,k,sp,sep,a,b⟩
  have ne : e = (!d) := by cases e <;> cases d <;> simp_all only [Bool.not_true,Bool.not_false] <;> contradiction
  obtain ⟨part,away⟩ := sp.swap sep
  rw [ne,Bool.not_not]
  exact ⟨k,g,part,away,b,a⟩

theorem Tables.sub (a : Tables I x f s L) : HeapSub f s.heap := by
  obtain ⟨_,_,sp,sep,_⟩ := a false
  rw [sp.eq];exact fun _ _ e => rightRead sp.sep (rightRead sep e)

theorem Tables.frame (a : Tables I x f s L) (b : Bridge.Frame (small s) (small t)) :
    Tables I x f t L := by
  have heads (d) : Find.head t d = Find.head s d := by
    cases d
    · exact b.low 4 (by decide)
    exact b.low 5 (by decide)
  intro d
  rw [show t.heap = s.heap from b.heap,heads,heads]
  exact a d

def initial (l r : List SiteData) : Lists := fun d => if d then r else l

theorem start (a : Cell.Pair s t x I l r) :
    Tables I x s.heap t (initial l r) ∧ edges (initial l r) = [] := by
  obtain ⟨y,left,right,eq⟩ := a.rows
  obtain ⟨g,part,b⟩ := unpack left
  obtain ⟨k,sp,c⟩ := unpack right
  rw [part.eq] at sp
  have low : Side I x false g (Find.head t false) l := by
    rw [show Find.head t false = Bands.slot y 4 from eq];exact b
  refine ⟨table (d:=true) sp part.sep c low,?_⟩
  have clean {d : Bool} {f : Heap} {u : Bank} {ss} (a : Cell.Attached I x d f u ss) :
      pairs ss = [] := by
    obtain ⟨_,_,_,_,trace,_⟩ := a.trace
    rw [pairs,List.filterMap_eq_nil_iff.mpr (fun z m => (trace.clean z m).2.1)];rfl
  change pairs l ++ pairs r = []
  rw [clean left,clean right];rfl

theorem added (d : Bool) (p q : Loc) (ss : List SiteData)
    (e : pairs ss = (p,q)::pairs (L d)) :
    (edges (Function.update L d ss)).Perm ((p,q)::edges L) := by
  cases d
  · simp [edges,e]
  simp only [edges,Function.update_self,Function.update_of_ne (by decide : false ≠ true),e]
  exact List.perm_middle

end Log
end DCH.Unified.Merger.DisjointCoreCreate
