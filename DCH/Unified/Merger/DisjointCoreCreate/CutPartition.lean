module
public import DCH.Unified.Merger.DisjointCoreCreate.CutRows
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

variable {g h : Heap} {cs : List Cut} {w p : Word}

def Definitions (g : Heap) (cs : List Cut) := ∀ c ∈ cs,
  g.lookup c.left.cache = some (cutPointRow c.left.point) ∧
  g.lookup c.right.cache = some (cutPointRow c.right.point)

def linkedRows (row : Cut → Word → Word → Row) (g : Heap) : List Cut → Word → Prop
  | [], _ => True
  | c::cs, before => g.lookup c.addr = some (row c before (front (cs.map Cut.addr))) ∧
      linkedRows row g cs (.ptr c.addr)

theorem linkedRows.owns (n : ℕ) {row : Cut → Word → Word → Row}
    (l : linkedRows row h cs p)
    (fields : ∀ c before next, row c before next 0 = .ptr c.left.cache ∧
      row c before next 1 = .ptr c.right.cache ∧ row c before next 2 = next) (pts : Definitions h cs)
    (sub : HeapSub g h) (a : Inventory g (cs.flatMap Cut.ids)) :
    (cutDestructor n).owns (front (cs.map Cut.addr)) g := by
  induction cs generalizing p g with
  | nil =>
    have e : g = ∅ := by
      apply Finmap.ext_lookup
      intro i
      simp [Finmap.lookup_eq_none,← Finmap.mem_keys,a.keys]
    rw [e];exact Chain.nil
  | cons c cs ih =>
    have inv : Inventory g ([c.left.cache,c.right.cache] ++ c.addr :: cs.flatMap Cut.ids) :=
      a.reorder (List.perm_middle.symm)
    obtain ⟨b,k,x,pair,rest⟩ := inv.split
    obtain ⟨u,v,y,left,right⟩ := Inventory.split (ns:=[c.left.cache]) (ms:=[c.right.cache]) pair
    have lo := left.read (split_left (split_left sub x) y) List.mem_cons_self
      (pts _ List.mem_cons_self).1
    have hi := right.read (split_right (split_left sub x) y) List.mem_cons_self
      (pts _ List.mem_cons_self).2
    have rd := rest.read (split_right sub x) List.mem_cons_self l.1
    obtain ⟨fr,nd⟩ := List.nodup_cons.mp rest.simple
    have tail : Inventory (k.erase c.addr) (cs.flatMap Cut.ids) := .from_keys (by
      rw [Finmap.keys_erase,rest.keys,List.toFinset_cons,Finset.erase_insert (by simpa using fr)]) nd
    have same : (k.erase c.addr).insert c.addr (row c p (front (cs.map Cut.addr))) = k := by
      apply Finmap.ext_lookup
      intro i
      by_cases e : i = c.addr
      · subst i;rw [Finmap.lookup_insert,rd]
      rw [Finmap.lookup_insert_of_ne _ e,Finmap.lookup_erase_ne e]
    have inc : HeapSub (k.erase c.addr) h := by
      intro i r rd
      by_cases e : i = c.addr
      · subst i;rw [Finmap.lookup_erase] at rd;contradiction
      rw [Finmap.lookup_erase_ne e] at rd
      exact split_right sub x _ _ rd
    have back := ih l.2 (fun _ m => pts _ (.tail _ m)) inc tail
    rw [x.eq,← same]
    obtain ⟨f0,f1,f2⟩ := fields c p (front (cs.map Cut.addr))
    refine Chain.cons (a:=b) (b:=k.erase c.addr) ?_ (f2.symm ▸ back) (by simp) (same.symm ▸ x.sep)
    refine ⟨u,v,y.eq,y.sep,?_,v,∅,Finmap.union_empty.symm,
      rows_disjoint_comm (TieBookWrapper.emptySep _),?_,rfl⟩
    · rw [f0]
      exact plain_owns (n:=n) (j:=9) left.keys left.simple ⟨rfl,_,lo,rfl⟩
    rw [f1]
    exact plain_owns (n:=n) (j:=9) right.keys right.simple ⟨rfl,_,hi,rfl⟩

theorem linked.owns (n : ℕ) (l : linked h cs p) (pts : Definitions h cs)
    (sub : HeapSub g h) (a : Inventory g (cs.flatMap Cut.ids)) :
    (cutDestructor n).owns (front (cs.map Cut.addr)) g := by
  have rows : linkedRows cutRow h cs p := by
    clear a pts sub
    induction cs generalizing p with
    | nil => trivial
    | cons c cs ih => exact ⟨l.1,ih l.2⟩
  exact rows.owns n (fun _ _ _ => ⟨rfl,rfl,rfl⟩) pts sub a

theorem Tape.owned (a : Tape g w cs) (n : ℕ) : (cutDestructor n).owns w g := by
  rw [head_of a.links]
  exact (build_links a.links a.rows).owns n a.points (fun _ _ => id) a.inv

end Cuts
end DCH.Unified.Merger.DisjointCoreCreate
