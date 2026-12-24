module
public import DCH.Unified.Merger.DisjointCoreWindow.ExpiredCut
public import DCH.Unified.Merger.DisjointCore.UnlinkCut
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

/-- A physical cut list, including the two links of every scrubbed row. -/
structure Deck (h : Heap) (root : ℕ) (d : Bool) (cs : List Cut) : Prop where
  distinct : (root :: cs.flatMap Cut.ids).Nodup
  points : ∀ c ∈ cs, h.lookup c.left.cache = some (cutPointRow c.left.point) ∧
    h.lookup c.right.cache = some (cutPointRow c.right.point)
  header : ∃ row, h.lookup root = some row ∧ row (cutHeadField d) = front (cs.map Cut.addr)
  forward : Walk h 2 (cs.map Cut.addr)
  backward : Walk h 7 (cs.map Cut.addr).reverse
  payload : ∀ c ∈ cs, ∃ p q, h.lookup c.addr = some (cutRow c p q)

variable {h g : Heap} {root : ℕ} {d : Bool} {cs l u : List Cut} {c : Cut}

theorem Deck.unique (a : Deck h root d cs) : (root :: cs.map Cut.addr).Nodup :=
  ((Cut.addr_sub _).cons_cons _).nodup a.distinct

theorem Deck.read (a : Deck h root d cs) (e : cs = l ++ c :: u) :
    h.lookup c.addr = some (cutRow c (optPtr (l.map Cut.addr).getLast?)
      (front (u.map Cut.addr))) := by
  obtain ⟨p,q,lk⟩ := a.payload c (by simp [e])
  have f := a.forward
  have b := a.backward
  simp only [e,List.map_append,List.map_cons,List.reverse_append,List.reverse_cons,
    List.append_assoc,List.singleton_append] at f b
  obtain ⟨_,fr,next_⟩ := f.head
  obtain ⟨_,br,prev_⟩ := b.head
  obtain rfl := Option.some.inj (fr.symm.trans lk)
  obtain rfl := Option.some.inj (br.symm.trans lk)
  rw [front,List.head?_reverse] at prev_
  change p = _ at prev_
  change q = _ at next_
  rwa [← prev_,← next_]

theorem Deck.make (nd : (root :: cs.flatMap Cut.ids).Nodup)
    (pts : ∀ c ∈ cs, h.lookup c.left.cache = some (cutPointRow c.left.point) ∧
      h.lookup c.right.cache = some (cutPointRow c.right.point))
    (hd : ∃ row, h.lookup root = some row ∧ row (cutHeadField d) = front (cs.map Cut.addr))
    (rd : ∀ i (hi : i < cs.length), h.lookup cs[i].addr =
      some (cutRow cs[i] (prev (cs.map Cut.addr) i) (next (cs.map Cut.addr) i))) :
    Deck h root d cs := by
  have read (l : List ℕ) (i : ℕ) (u : List ℕ) (e : cs.map Cut.addr = l ++ i::u) :
      ∃ row, h.lookup i = some row ∧ row 7 = optPtr l.getLast? ∧ row 2 = front u := by
    have lt : l.length < cs.length := by
      have len := congrArg List.length e
      simp at len;omega
    have addr : cs[l.length].addr = i := by
      have hit : (cs.map Cut.addr)[l.length]? = some i := by simp [e]
      simpa [lt] using hit
    have got := rd _ lt
    rw [addr] at got
    refine ⟨_,got,?_,?_⟩
    · change prev _ _ = _
      simp [e,prev]
    change next _ _ = _
    simp [e,next,List.getElem?_append_right,front,List.head?_eq_getElem?]
  refine ⟨nd,pts,hd,of_links ?_,of_links ?_,?_⟩
  · intro l i u e
    obtain ⟨row,lk,_,q⟩ := read l i u e;exact ⟨row,lk,q⟩
  · intro l i u e
    have rev := congrArg List.reverse e
    simp only [List.reverse_reverse,List.reverse_append,List.reverse_cons,List.append_assoc,
      List.singleton_append] at rev
    obtain ⟨row,lk,p,_⟩ := read _ _ _ rev
    exact ⟨row,lk,by simpa only [List.getLast?_reverse,front] using p⟩
  intro v m
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  exact ⟨_,_,rd i hi⟩

theorem Deck.move (a : Deck h root d cs)
    (fixed : ∀ i ∈ cs.flatMap Cut.ids, g.lookup i = h.lookup i)
    (hd : ∃ row, g.lookup root = some row ∧ row (cutHeadField d) = front (cs.map Cut.addr)) :
    Deck g root d cs := by
  have same := fun i m => fixed i ((Cut.addr_sub _).subset m)
  have pts (z) (m : z ∈ cs) := a.points z m
  refine ⟨a.distinct,fun z m => ⟨(fixed _ (List.mem_flatMap.mpr
    ⟨_,m,by simp [Cut.ids]⟩)).trans (pts z m).1,(fixed _ (List.mem_flatMap.mpr
      ⟨_,m,by simp [Cut.ids]⟩)).trans (pts z m).2⟩,hd,a.forward.move (fun i m _ rd => ⟨_,(same i m).trans rd,rfl⟩),
    a.backward.move (fun i m _ rd => ⟨_,(same i (List.mem_reverse.mp m)).trans rd,rfl⟩),?_⟩
  intro z m
  obtain ⟨_,_,rd⟩ := a.payload z m
  exact ⟨_,_,(same _ (List.mem_map_of_mem m)).trans rd⟩

end CutList

end DCH.Unified.Merger.DisjointCoreWindow
