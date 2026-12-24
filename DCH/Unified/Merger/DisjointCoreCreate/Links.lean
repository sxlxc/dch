module
public import DCH.Unified.Merger.DisjointCoreCreate.SourceView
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

variable {j : Fin 10} {h : Heap} {r : Row} {v : Loc} {xs ys : List Loc}

theorem wire_at (lk : h.lookup v.addr = some r) (nd : (ids (xs ++ v::ys)).Nodup) :
    (wire j h (xs ++ v::ys)).lookup v.addr = some (Function.update r j (first ys)) := by
  induction xs with
  | nil => exact top_read lk (List.nodup_cons.mp nd).1
  | cons x xs ih =>
    obtain ⟨fr,uniq⟩ := List.nodup_cons.mp nd
    have ne : x.addr ≠ v.addr := fun e =>
      fr (List.mem_map.mpr ⟨v,List.mem_append_right _ List.mem_cons_self,e.symm⟩)
    rw [List.cons_append,wire,updField_lookup_ne _ _ (by simpa using ne)]
    exact ih uniq

theorem doubly_at (lk : h.lookup v.addr = some r) (nd : (ids (xs ++ v::ys)).Nodup) :
    (doubly h (xs ++ v::ys)).lookup v.addr =
      some (Function.update (Function.update r 9 (first ys)) 8 (first xs.reverse)) := by
  have rev : (xs ++ v::ys).reverse = ys.reverse ++ v::xs.reverse := by simp
  have uniq : (ids (ys.reverse ++ v::xs.reverse)).Nodup := by
    rw [← rev,ids,List.map_reverse,List.nodup_reverse];exact nd
  rw [doubly,rev]
  exact wire_at (wire_at lk nd) uniq

theorem doubly_away {i : ℕ} (n : i ∉ ids xs) : (doubly h xs).lookup i = h.lookup i := by
  have rev : i ∉ ids xs.reverse := by simpa [ids] using n
  rw [doubly,outside rev,outside n]

theorem link_index (nd : (ids (xs ++ v::ys)).Nodup) :
    let ns := ids (xs ++ v::ys)
    prev ns (ns.idxOf v.addr) = first xs.reverse ∧ next ns (ns.idxOf v.addr) = first ys := by
  intro ns
  have fresh : v.addr ∉ ids xs := by
    rw [ids,List.map_append,List.nodup_append] at nd
    exact fun m => nd.2.2 _ m _ List.mem_cons_self rfl
  have eq : ns = ids xs ++ v.addr :: ids ys := List.map_append ..
  have idx : ns.idxOf v.addr = (ids xs).length := by
    rw [eq,List.idxOf_append_of_notMem fresh,List.idxOf_cons_self,Nat.add_zero]
  rw [idx,eq,prev,next,List.take_left,List.getElem?_append_right (by omega)]
  constructor
  · simp [first,ids,front]
  simp [first,ids,front,List.head?_eq_getElem?]

theorem loc_update (v : Loc) (l n p q : Word) :
    Function.update (Function.update (locRow v l n .nil .nil) 9 q) 8 p = locRow v l n p q := by
  funext i;fin_cases i <;> rfl

theorem link_row {x : Data} (nd : (ids x.hull).Nodup) {l n : Word}
    (lk : h.lookup v.addr = some (locRow v l n .nil .nil)) :
    ∃ p q, x.hullLinks v p q ∧ (doubly h x.hull).lookup v.addr = some (locRow v l n p q) := by
  by_cases m : v.addr ∈ ids x.hull
  · obtain ⟨a,ma,e⟩ := List.mem_map.mp m
    obtain ⟨xs,ys,eq⟩ := List.append_of_mem ma
    have lk' : h.lookup a.addr = some (locRow v l n .nil .nil) := e ▸ lk
    rw [eq] at nd
    have read := doubly_at lk' nd
    rw [loc_update,e] at read
    have pair := link_index nd
    refine ⟨_,_,?_,by rw [eq];exact read⟩
    rw [Data.hullLinks,ite_eq_left m,eq,← e]
    exact ⟨pair.1.symm,pair.2.symm⟩
  exact ⟨.nil,.nil,by rw [Data.hullLinks,ite_eq_right m];exact ⟨rfl,rfl⟩,
    (doubly_away m).trans lk⟩

theorem doubly_frame {a f : Heap} (part : TieBookWrapper.Split h a f)
    (inside : ∀ i ∈ ids xs, i ∈ a) : TieBookWrapper.Split (doubly h xs) (doubly a xs) f := by
  have move {u b : Heap} (split : TieBookWrapper.Split u b f) (j : Fin 10)
      (vs : List Loc) (live : ∀ i ∈ ids vs, i ∈ b) :
      TieBookWrapper.Split (wire j u vs) (wire j b vs) f := by
    induction vs with
    | nil => exact split
    | cons v vs ih =>
      apply (ih (fun _ m => live _ (.tail _ m))).poke
      rintro i e
      obtain rfl := Option.some.inj e
      rw [← Finmap.mem_keys,wire_keys]
      exact Finmap.mem_keys.mpr (live _ List.mem_cons_self)
  refine move (move part 9 xs inside) 8 _ ?_
  intro i mi
  rw [← Finmap.mem_keys,wire_keys]
  exact Finmap.mem_keys.mpr (inside i (by simpa [ids] using mi))

end DCH.Unified.Merger.DisjointCoreCreate
