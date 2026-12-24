module
public import DCH.Unified.Merger.DisjointCoreBack.Payment
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

open DisjointCoreCreate
namespace Slab

structure Untouched (p : Plan) (f : Heap) (i : ℕ) : Prop where
  base : i ∈ f
  loc : i ∉ p.vs.map Loc.addr
  pre : p.hook.pre ≠ some i
  post : p.hook.post ≠ some i
  root : p.hook.root ≠ i

variable {p : Plan} {i : ℕ} {h f g : Heap} {j : Fin 10}

theorem Untouched.stop (n : Untouched p f i) : p.stop ≠ some i :=
  fun m => n.loc (List.mem_of_getLast? m)

theorem Published.lookup_of_unpainted {old vs w e y}
    (pub : Published old vs w j e f y) (live : i ∈ f)
    (pre : e.pre ≠ some i) (post : e.post ≠ some i) (root : e.root ≠ i)
    (unpainted : ∀ cs ws, cs.map Cut.symbolic = w.result.2 → Mark.Trace false vs cs ws →
      i ∉ Mark.keys ws) :
    y.lookup i = (clearRetired f old vs).lookup i := by
  obtain ⟨c,cs,ws,dis,tape,sym,_,tr,rfl⟩ := pub.parts
  have tail_ : tail cs none ≠ some i := by
    intro e
    have m : (cs.map Cut.addr).getLast? = some i := by simpa [tail] using e
    apply dis _ _ live
    rw [← Finmap.mem_keys,tape.keys,List.mem_toFinset]
    exact (Cut.addr_sub _).subset (List.mem_of_getLast? m)
  have hook (x : Heap) : (e.result j cs x).lookup i = x.lookup i := by
    have first_ : (cs.map Cut.addr).head? ≠ some i := by
      intro e
      apply dis _ _ live
      rw [← Finmap.mem_keys,tape.keys,List.mem_toFinset]
      exact (Cut.addr_sub _).subset (List.mem_of_head? e)
    simp only [Hook.result,updField_lookup_ne _ _ post,updField_lookup_ne _ _ first_]
    unfold Hook.forward
    cases eq : e.pre with
    | none => rw [updField_lookup_ne _ _ (by simpa using root),updField_lookup_ne _ _ tail_]
    | some a =>
      have ne : some a ≠ some i := eq ▸ pre
      rw [updField_lookup_ne _ _ ne,updField_lookup_ne _ _ tail_]
  rw [hook,Mark.away (unpainted cs ws sym tr),Finmap.lookup_union_right (fun m => dis _ m live)]

theorem Untouched.preserve (n : Untouched p f i) (a : Ready p h f) (b : Result p j f g) :
    g.lookup i = h.lookup i := by
  obtain ⟨k,t,_,sp,_,_,_,_,u⟩ := a.retire
  obtain ⟨tmp,hp,sep,_⟩ := u.scratch
  change p.slice t = tmp ∪ f at hp
  have base : t.lookup i = f.lookup i := by
    rw [← updField_lookup_ne 1 .nil n.stop,← Plan.slice,hp,Finmap.lookup_union_right
      (fun m => sep _ m n.base)]
  have live : i ∈ t := by
    obtain ⟨_,lk⟩ := Finmap.mem_iff.mp n.base
    exact Finmap.mem_of_lookup_eq_some (base.trans lk)
  obtain ⟨y,pub,rfl⟩ := b.output
  rw [updField_lookup_ne _ _ n.stop,
    pub.lookup_of_unpainted n.base n.pre n.post n.root (fun _ _ _ tr => ?_),
    clear_away n.loc,sp.eq,Finmap.lookup_union_right (fun m => sp.sep _ m live),base]
  intro m
  apply n.loc
  exact (tr.sub.map Loc.addr).subset (by rwa [List.map_map])


end Slab

open Archive Anchor

structure Segment.Outside (l : Segment) (i : ℕ) : Prop where
  pre : l.ends.pre ≠ some i
  post : l.ends.post ≠ some i
  first : l.ends.first ≠ some i
  last : l.ends.last ≠ some i
  top : l.ends.top ≠ some i
  loc : ∀ a, (i,a) ∉ batch l.fresh
  index : ∀ u ∈ l.updates, u.row ≠ i

theorem Segment.Outside.keep {l : Segment} {i : ℕ} (n : l.Outside i) (h : Heap) (j : Fin 10) :
    (l.result j h).lookup i = h.lookup i := by
  rw [Segment.result,Ends.patch,updField_lookup_ne _ _ n.top,updField_lookup_ne _ _ n.last,
    updField_lookup_ne _ _ n.first,updField_lookup_ne _ _ n.post,updField_lookup_ne _ _ n.pre,
    Anchor.away n.loc,Reindex.away n.index]

end DCH.Unified.Merger.DisjointCoreBack
