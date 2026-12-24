module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexFull
import Mathlib.Tactic

/-! A suspended site can be traversed from its lane slice alone. The empty slice is recognized by the successor of the high endpoint. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack MergerBands
open TieBookWrapper (Heap Row)
open DisjointCoreCreate.Incident (Read)
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
namespace Indexing

variable {M : Layout} {h g k : Heap} {i j n : ℕ} {r : Row} {z : SiteData} {d : Bool}
  {us vs : List Reindex.Update} {ss : List SiteData} {w : Word} {p q : ℕ → List Word}

open DisjointCoreCreate InitLane
open Incident (Route start Tour walk endSplit)
variable {x : Data} {v : Loc} {l t : Segment} {P : ℕ → Prop}

structure Links (x : Data) (h : Heap) : Prop where
  unique : ∀ d, ((x.lane d).map Loc.addr).Nodup
  path : ∀ d, Mark.path h (x.lane d)
  back : ∀ v ∈ x.all, Read h v.cache 6 (.ptr v.addr)

theorem Links.front (lanes : ∀ d, SpineFront.LaneRows h d (x.lane d)) : Links x h := by
  refine ⟨fun d => (lanes d).unique,?_,?_⟩
  · intro d
    have trail {vs ys : List Loc} (eq : x.lane d = ys ++ vs) : Mark.path h vs := by
      induction vs generalizing ys with
      | nil => trivial
      | cons v vs ih =>
        have len : ys.length < (x.lane d).length := by simp [eq]
        have at_ : (x.lane d)[ys.length] = v := by simp [eq]
        obtain ⟨_,_,⟨_,lk,_,n,p,_⟩,_⟩ := (lanes d).cells _ len
        rw [at_] at lk p
        refine ⟨⟨_,lk,n.trans ?_,p⟩,ih (ys:=ys++[v]) (by simp [eq])⟩
        rw [eq,List.map_append,DisjointCore.next,InitLane.first,DisjointCore.front,
          List.getElem?_append_right (by simp)]
        simp [List.head?_eq_getElem?]
    exact trail (ys:=[]) rfl
  intro v m
  obtain ⟨d,m⟩ : ∃ d, v ∈ x.lane d :=
    (List.mem_append.mp m).elim (fun t => ⟨false,t⟩) (fun t => ⟨true,t⟩)
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  obtain ⟨_,lk,_,ptr⟩ := ((lanes d).cells _ hi).2.2.2
  exact ⟨_,lk,ptr⟩

theorem Links.suffix {xs ys : List Loc} (a : Links x h) (eq : x.lane d = xs ++ ys) :
    Mark.path h ys := by
  have path := a.path d
  rw [eq] at path
  clear eq
  induction xs with
  | nil => exact path
  | cons v xs ih => exact ih path.2

theorem Links.read (a : Links x h) (m : v ∈ x.all) :
    Anchor.Linked h v ∧ ∃ w, Read h v.addr 1 w := by
  have at_ {d} (mv : v ∈ x.lane d) : Anchor.Linked h v ∧ ∃ w, Read h v.addr 1 w := by
    obtain ⟨pre,tail,eq⟩ := List.append_of_mem mv
    obtain ⟨_,lk,n,ptr⟩ := (a.suffix eq).1
    obtain ⟨_,rd,_⟩ := a.back _ m
    exact ⟨⟨⟨_,lk,ptr⟩,Finmap.mem_of_lookup_eq_some rd⟩,_,_,lk,n⟩
  exact (List.mem_append.mp m).elim (at_ (d:=false)) (at_ (d:=true))

theorem Links.route (a : Links x h) (high : z.hi.vertex ∈ x.all)
    (owner : z.owner ≠ none → z.inner = []) (span : z.owner = none → Log.Slice x d z) :
    Route h z := by
  cases own : z.owner with
  | some o =>
    obtain ⟨w,rd⟩ := (a.read high).2
    refine ⟨_,rd,?_⟩
    simp [start,own,owner (by simp [own])]
    exact .done
  | none =>
    obtain ⟨l,r,eq,lo,hi⟩ := span own
    have simple := a.unique d
    cases e : z.inner with
    | nil =>
      rw [e,List.append_nil] at eq hi
      rw [e,List.nil_append] at lo
      obtain ⟨u,rfl⟩ := endSplit hi
      cases r with
      | nil => contradiction
      | cons v vs =>
        have ev := Option.some.inj lo
        rw [List.append_assoc,List.singleton_append] at eq
        obtain ⟨_,lk,n,_⟩ := (a.suffix eq).1
        exact ⟨.ptr v.addr,⟨_,lk,n⟩,by rw [ev];simp [start,e];exact .done⟩
    | cons v vs =>
      rw [e,List.cons_append] at lo
      have ev := Option.some.inj lo
      rw [e,List.getLast?_append_of_ne_nil l (l₂:=v::vs) (by simp)] at hi
      obtain ⟨us,split⟩ := endSplit hi
      rw [e,split,List.append_assoc l,List.append_assoc us,List.singleton_append] at eq
      have path := a.suffix eq
      rw [eq,List.map_append,List.nodup_append] at simple
      obtain ⟨go,rd⟩ := walk path simple.2.1
      rw [← List.singleton_append] at go
      refine ⟨_,rd,?_⟩
      have ne : first r ≠ .ptr v.addr := by
        have nd := simple.2.1
        rw [← List.singleton_append,← List.append_assoc,← split,List.cons_append] at nd
        intro bad
        exact (List.nodup_cons.mp nd).1 (List.mem_map.mpr <| by
          cases r with
          | nil => contradiction
          | cons w ws => exact ⟨w,List.mem_append_right _ List.mem_cons_self,Word.ptr.inj bad⟩)
      rw [start,← ev,ite_eq_left ⟨by simp [own],ne⟩]
      rw [← List.append_assoc,← split] at go
      rw [e,split,List.dropLast_concat]
      exact go

end Indexing

end DCH.Unified.Merger.PhysMergerFinal.Finish
