module
public import DCH.Unified.Merger.DisjointCoreCreate.Extract
public import DCH.Unified.Merger.DisjointCoreCreate.CutSeek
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
open TieBookWrapper (Split rightRead)
namespace Cuts

/-- During emission the forward spine runs in reverse order. Field 7 already
points to the preceding cut in the final order. -/
def backs (g : Heap) (cs : List Cut) :=
  ∀ (xs : List Cut) c ys, cs = xs ++ c :: ys →
    ∃ w, g.lookup c.addr = some (cutRow c (optPtr (xs.map Cut.addr).getLast?) w)

structure Tape (g : Heap) (w : Word) (cs : List Cut) (building : Bool := false) : Prop where
  keys : g.keys = (cs.flatMap Cut.ids).toFinset
  nd : (cs.flatMap Cut.ids).Nodup
  points : ∀ c ∈ cs, g.lookup c.left.cache = some (cutPointRow c.left.point) ∧
    g.lookup c.right.cache = some (cutPointRow c.right.point)
  links : Spine 2 g w (cs.map Cut.addr)
  rows : backs g (if building then cs.reverse else cs)
  blank : ∀ c ∈ cs, c.hitSites = noHits

variable {s : Mem} {g f : Heap} {cs : List Cut} {w : Word} {c : Cut}

theorem head_of {ids : List ℕ} (sp : Spine 2 g w ids) : w = front ids := by
  cases ids with
  | nil => exact sp
  | cons => exact sp.1

theorem Tape.inv {b} (a : Tape g w cs b) : Inventory g (cs.flatMap Cut.ids) :=
  .from_keys a.keys a.nd

def addCut (g : Heap) (c : Cut) (w : Word) :=
  ((g.insert c.right.cache (cutPointRow c.right.point)).insert c.left.cache
    (cutPointRow c.left.point)).insert c.addr (cutRow c w w)

theorem Tape.cons (a : Tape g w cs true) (empty : c.hitSites = noHits)
    (fr : c.right.cache ∉ g) (fl : c.left.cache ∉ g.insert c.right.cache (cutPointRow c.right.point))
    (fc : c.addr ∉ (g.insert c.right.cache (cutPointRow c.right.point)).insert c.left.cache
      (cutPointRow c.left.point)) : Tape (addCut g c w) (.ptr c.addr) (c::cs) true := by
  simp only [Finmap.mem_insert,not_or] at fl fc
  have keep (i) (m : i ∈ g) : (addCut g c w).lookup i = g.lookup i := by
    have left : i ≠ c.left.cache := fun e => fl.2 (e ▸ m)
    have right : i ≠ c.right.cache := fun e => fr (e ▸ m)
    have top : i ≠ c.addr := fun e => fc.2.2 (e ▸ m)
    rw [addCut,Finmap.lookup_insert_of_ne _ top,Finmap.lookup_insert_of_ne _ left,
      Finmap.lookup_insert_of_ne _ right]
  have mem (i) (m : i ∈ cs.flatMap Cut.ids) := Finmap.mem_keys.mp
    (show i ∈ g.keys by rw [a.keys];exact List.mem_toFinset.mpr m)
  refine ⟨by simp [addCut,keys_insert_eq,a.keys,Cut.ids],?_,?_,⟨rfl,_,Finmap.lookup_insert _,
    a.links.mono (fun i h => keep _ (mem i ((Cut.addr_sub _).subset h)))⟩,?_,by simpa [empty] using a.blank⟩
  · simp only [List.flatMap_cons,Cut.ids,List.cons_append,List.nil_append,List.nodup_cons,
      List.mem_cons,not_or]
    exact ⟨⟨fc.1,fc.2.1,fun m => fc.2.2 (mem _ m)⟩,⟨fl.1,fun m => fl.2 (mem _ m)⟩,
      fun m => fr (mem _ m),a.nd⟩
  · intro d m
    rcases List.mem_cons.mp m with rfl|m
    · rw [addCut,Finmap.lookup_insert_of_ne _ (Ne.symm fc.1),Finmap.lookup_insert,
        Finmap.lookup_insert_of_ne _ (Ne.symm fc.2.1),Finmap.lookup_insert_of_ne _ (Ne.symm fl.1),
        Finmap.lookup_insert]
      exact ⟨rfl,rfl⟩
    obtain ⟨l,r⟩ := a.points _ m
    exact ⟨(keep _ (Finmap.mem_of_lookup_eq_some l)).trans l,
      (keep _ (Finmap.mem_of_lookup_eq_some r)).trans r⟩
  intro xs d ys eq
  change (c::cs).reverse = _ at eq
  have rev := congrArg List.reverse eq
  simp only [List.reverse_reverse,List.reverse_append,List.reverse_cons,List.append_assoc,
    List.singleton_append] at rev
  cases v : ys.reverse with
  | nil =>
    rw [v,List.nil_append] at rev
    obtain ⟨rfl,rfl⟩ := List.cons.inj rev
    have e := head_of a.links
    rw [List.map_reverse,front,List.head?_reverse] at e
    rw [← e]
    exact ⟨_,Finmap.lookup_insert _⟩
  | cons z zs =>
    rw [v,List.cons_append] at rev
    obtain ⟨_,k⟩ := List.cons.inj rev
    have mem : d ∈ cs := by simp [k]
    obtain ⟨p,lk⟩ := a.rows xs d zs.reverse (by simp [k])
    exact ⟨_,(keep _ (Finmap.mem_of_lookup_eq_some lk)).trans lk⟩

end Cuts
end DCH.Unified.Merger.DisjointCoreCreate
