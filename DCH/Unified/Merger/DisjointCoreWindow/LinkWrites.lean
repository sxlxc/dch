module
public import DCH.Unified.Merger.DisjointCoreWindow.PacketAssets
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

namespace TaggedLane

variable {h g : Heap} {v : Loc} {a b : Pair} {e : Option Endpoints} {row : Row}
  {i : ℕ} {p q u w : Word}

theorem write_at (lk : h.lookup i = some row) (n : ℕ) (j : Fin 10) (x : Word) :
    (updField h (some n) j x).lookup i =
      some (if i = n then Function.update row j x else row) := by
  by_cases eq : i = n
  · subst n;rw [ite_eq_left rfl];exact updField_lookup_self _ _ lk
  rw [ite_eq_right eq,updField_lookup_ne _ _ (mt Option.some.inj (Ne.symm eq)),lk]

theorem join_node (lk : h.lookup v.node = some (searchRow v p q u w))
    (l : v.node ≠ a.loc) (r : v.node ≠ b.loc) :
    (joinPair h a b).lookup v.node = some (searchRow v
      (if v.node = b.node then .ptr a.node else p)
      (if v.node = a.node then .ptr b.node else q) u w) := by
  have rd := (updField_lookup_ne 1 (.ptr b.loc) (mt Option.some.inj l.symm)
    (h:=h)).trans lk
  have step := (updField_lookup_ne 3 (.ptr a.loc) (mt Option.some.inj r.symm)).trans rd
  rw [joinPair,write_at (write_at step _ _ _)]
  split_ifs <;> congr 1 <;> funext i <;> fin_cases i <;> rfl

def StableFields (h g : Heap) := ∀ i row, h.lookup i = some row →
    ∃ r, g.lookup i = some r ∧ r 6 = row 6 ∧ r 7 = row 7

theorem StableFields.trans {k : Heap} (one : StableFields h k) (two : StableFields k g) :
    StableFields h g := by
  intro i row lk
  obtain ⟨_,rd,l,r⟩ := one i row lk
  obtain ⟨_,get,x,y⟩ := two i _ rd
  exact ⟨_,get,x.trans l,y.trans r⟩

theorem stable_write (n) (j : Fin 10) (x) (a : j ≠ 6) (b : j ≠ 7) :
    StableFields h (updField h (some n) j x) := by
  intro i row lk
  refine ⟨_,write_at lk _ _ _,?_⟩
  split
  · exact ⟨Function.update_of_ne a.symm ..,Function.update_of_ne b.symm ..⟩
  exact ⟨rfl,rfl⟩

theorem stable_pair (a b : Pair) : StableFields h (joinPair h a b) :=
  (stable_write _ 1 _ (by decide) (by decide)).trans
    ((stable_write _ 3 _ (by decide) (by decide)).trans
      ((stable_write _ 4 _ (by decide) (by decide)).trans
        (stable_write _ 3 _ (by decide) (by decide))))

theorem stable_link : StableFields h (linked h a b e) := by
  cases e
  · exact stable_pair _ _
  exact (stable_pair _ _).trans (stable_pair _ _)

theorem stable_live (same : StableFields h g)
    (cache : ∃ row, h.lookup v.cache = some row ∧ row 6 = .ptr v.addr) {u : IncidentRec}
    (idx : IndexedLoc h v u) (keep : g.lookup u.addr = h.lookup u.addr) : Live g v := by
  obtain ⟨_,lk,key⟩ := cache
  obtain ⟨_,rd,six,_⟩ := same _ _ lk
  obtain ⟨_,at_,inc,cut⟩ := idx.loc
  obtain ⟨_,loc,r,s⟩ := same _ _ at_
  exact ⟨⟨_,rd,six.trans key⟩,u,⟨_,loc,r.trans inc,s.trans cut⟩,keep.trans idx.record⟩

end TaggedLane

end DCH.Unified.Merger.DisjointCoreWindow
