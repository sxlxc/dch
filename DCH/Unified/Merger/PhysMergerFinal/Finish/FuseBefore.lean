module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseKept
import Mathlib.Tactic

/-! Preservation of the lanes, headers and surviving pins during cut retirement. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

theorem own : (discard x d cs).cuts d = cs := by simp [discard]

theorem other (ne : d ≠ b) : (discard x d cs).cuts b = x.cuts b := by simp [discard,ne]

theorem Model.lanes (m : Model x h root d l r vs gone cs k c g)
    (a : State x root h) (b : Bool) : SpineFront.FullLanes k b ((discard x d cs).lane b) := by
  refine ⟨(a.lanes b).unique,fun i lt => ?_⟩
  obtain ⟨p,q,⟨_,lk,links⟩,_,rd,pin⟩ := (a.lanes b).cells i lt
  have off := off_addr (b:=d) a (List.getElem_mem (l:=x.lane b) lt)
  exact ⟨p,q,⟨_,(m.removed.outside off.1).trans lk,links⟩,
    _,(m.removed.outside off.2.1).trans rd,pin⟩

theorem pool_clear (a : State x root h) : root ∉ (x.cuts d).flatMap Cut.ids := by
  intro hit
  obtain ⟨_,mu,n⟩ := List.mem_flatMap.mp hit
  exact (List.nodup_cons.mp a.unique).1 (List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,mem_pool mu,n⟩)))

theorem Removed.other_head (del : Removed root d h cs gone left k)
    (off : root ∉ cs.flatMap Cut.ids) (lk : h.lookup root = some row) (ne : d ≠ b) :
    ∃ z, k.lookup root = some z ∧ z (cutHeadField b) = row (cutHeadField b) := by
  induction del with
  | init => exact ⟨_,lk,rfl⟩
  | @drop gone left right h' c prev ih =>
    obtain ⟨q,rd,keep⟩ := ih
    have clear (u) (m : u ∈ left ++ c::right) : root ∉ u.ids :=
      fun hit => off (List.mem_flatMap.mpr ⟨_,prev.order.subset (List.mem_append_right _ m),hit⟩)
    have no : (right.map Cut.addr).head? ≠ some root := by
      intro e
      obtain ⟨_,m,eq⟩ := List.mem_map.mp (List.mem_of_head? e)
      exact clear _ (List.mem_append_right _ (.tail _ m)) (eq ▸ List.mem_cons_self)
    rw [after_drop (clear c (by simp)),CutList.relink,updField_lookup_ne _ _ no]
    unfold bypassCut
    split
    · have field : cutHeadField b ≠ cutHeadField d := by
        cases b <;> cases d <;> first | contradiction | decide
      obtain ⟨_,rd',f⟩ := SpineFront.read_update rd (some root) (cutHeadField d)
        (optPtr (right.map Cut.addr).head?)
      exact ⟨_,rd',by simp [f,field,keep]⟩
    next j e =>
      have nj : j ≠ root := by
        rintro rfl
        obtain ⟨_,m,eq⟩ := List.mem_map.mp (List.mem_of_getLast? e)
        exact clear _ (List.mem_append_left _ m) (eq ▸ List.mem_cons_self)
      exact ⟨_,(updField_lookup_ne _ _ (mt Option.some.inj nj)).trans rd,keep⟩

theorem Model.heads (m : Model x h root d l r vs gone cs k c g)
    (a : State x root h) (b : Bool) :
    ∃ row, k.lookup root = some row ∧ row (cutHeadField b) = optPtr (Chord.first (discard x d cs) b) := by
  by_cases eq : d = b
  · subst b
    rw [Chord.first,own]
    exact m.deck.header
  rw [Chord.first,other eq]
  obtain ⟨_,lk,f⟩ := a.heads b
  obtain ⟨_,rd,z⟩ := m.removed.other_head (pool_clear a) lk eq
  exact ⟨_,rd,z.trans f⟩

theorem pool_disjoint (a : State x root h) (ne : d ≠ b) (mu : u ∈ x.cuts b) (hit : i ∈ u.ids) :
    i ∉ root :: (x.cuts d).flatMap Cut.ids := by
  have nd := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_cons.mp a.unique).2).1).2.1
  rw [List.flatMap_append,List.nodup_append] at nd
  have id : i ∈ (x.cuts b).flatMap Cut.ids := List.mem_flatMap.mpr ⟨_,mu,hit⟩
  intro mem
  rcases List.mem_cons.mp mem with eq|m
  · exact pool_clear a (eq ▸ id)
  cases b <;> cases d <;> first | contradiction | exact nd.2.2 _ id _ m rfl | exact nd.2.2 _ m _ id rfl

theorem Model.guards (m : Model x h root d l r vs gone cs k c g)
    (a : State x root h) : SpineFront.GuardRows (discard x d cs) k := by
  intro b u mu
  obtain ⟨l,r,br,p⟩ := a.guards b u (m.previous mu)
  refine ⟨l,r,br,?_⟩
  by_cases ne : d = b
  · subst b
    rw [own] at mu
    exact m.deck.pins _ mu _ _ p
  have keep (i) (hit : i ∈ u.ids) := m.removed.outside (pool_disjoint a ne (m.previous mu) hit)
  obtain ⟨⟨lp,rp⟩,_,lk,fields⟩ := p
  exact ⟨⟨(keep _ (by simp [Cut.ids])).trans lp,(keep _ (by simp [Cut.ids])).trans rp⟩,
    _,(keep _ List.mem_cons_self).trans lk,fields⟩

theorem Model.mark (m : Model x h root d l r vs gone cs k c g)
    (a : State x root h) (mu : v ∈ x.lane b) (off : v ∉ vs) (eq : v.shortcut = some i) :
    i ∈ ((discard x d cs).cuts b).map Cut.addr := by
  have old := a.marks b v mu i eq
  by_cases ne : d = b
  · subst b
    rw [own]
    have hit := (m.removed.order.map Cut.addr).symm.subset old
    rw [List.map_append] at hit
    rcases List.mem_append.mp hit with yes|yes
    · obtain ⟨_,mem,rfl⟩ := List.mem_map.mp yes
      exact (off (m.seen _ mem v mu eq)).elim
    exact yes
  rwa [other ne]

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
