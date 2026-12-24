module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactTrimShape
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Contact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open scoped Classical

variable {s t u : State} {f : Heap} {q : Exact.Query} {east pick : Bool} {τ : Params}

open OracleArray CertRefine Set
open SplitterFast (fastSplitter)
variable {z : SiteData} {v : Loc} {pre post : List Loc} {back : Bool}

variable {S T : Finset Point} {H : Finset Shortcut} {e : EdgeEquality S T H}
  {p r : Point} {sl : Slice (SiteInput S)} {a : Loc}

open Refine
variable {x : Data} {sd : Bool} {ys : List Loc} {U : Finset Point}

def Aligned (z : SiteData) (back : Bool) (s : State) (τ : Params) (sl : Slice (SiteInput S)) :=
  ∃ vs, Cut z back (bankRegs s 6) vs ∧ vs.map (Loc.eval τ) = sl.items.map SiteInput.p

theorem lane_nodup (lane : LaneAccess x sd f τ S) :
    ((x.lane sd).map (Loc.eval τ)).Nodup := by
  rw [lane.chain.order]
  exact (upperChain_increasing _).imp fun lt eq => lt.ne (congrArg Prod.fst eq)

theorem Result.west_cut (res : Result f false τ (x.lane sd) ys U e s q)
    (lane : LaneAccess x sd f τ S) (rows : SliceRows p r sl)
    (pts : z.inner.map (Loc.eval τ) = sl.items.map SiteInput.p)
    (sub : z.inner ⊆ x.lane sd) (len : z.keys.length = z.inner.length)
    (end_ : r ∈ upperVertices S) (range : e.point.1 ∈ Ico p.1 r.1) :
    Aligned z true s τ (trimSlice .high e.point.1 sl).1 := by
  have up := e.edge.2.2.2 _ end_ (e.column.1.trans range.2)
  obtain ⟨pre,v,post,shape,eq,key,low,high⟩ := locate rows pts (a:=q.b)
    (res.right.symm ▸ e.edge.2.1) (by rw [res.right];exact ⟨range.1.trans e.column.2.le,up⟩)
    sub (lane_nodup lane) res.first.2
  rw [res.right] at eq
  have target : bankRegs s 6 = .ptr v.cache := res.bank.1.1.trans (congrArg Word.ptr key)
  refine ⟨pre,target.symm ▸ high_cut shape len ?_,clipped rows pts (by rw [shape];simp) ?_⟩
  · intro u m h
    have same := Cached.same (τ:=τ) (a:=u) (v:=v)
      (lane.pin.caches _ (sub (by simp [shape,m]))) (lane.pin.caches _ (sub (by simp [shape]))) h
    exact (high u m).ne (congrArg Prod.fst same.symm)
  intro u
  have lt : e.point.1 < (v.eval τ).1 := eq.symm ▸ e.column.2
  rw [shape,List.mem_append,List.mem_cons]
  constructor
  · intro m
    have hu : u.eval τ ∈ upperVertices S := by
      rw [←mem_upperChain,←lane.chain.order]
      exact List.mem_map_of_mem (sub (by simp [shape,m]))
    have before := low _ m
    rw [eq] at before
    exact ⟨.inl m,(le_of_not_gt fun h => before.not_ge (e.edge.2.2.2 _ hu h)).trans e.column.1.le⟩
  rintro ⟨m,ok⟩
  change (u.eval τ).1 ≤ e.point.1 at ok
  rcases m with m|rfl|m
  · exact m
  · exact (lt.not_ge ok).elim
  exact ((lt.trans (high _ m)).not_ge ok).elim

theorem Result.east_cut (res : Result f true τ (x.lane sd) ys U e s q)
    (lane : LaneAccess x sd f τ S) (rows : SliceRows p r sl)
    (pts : z.inner.map (Loc.eval τ) = sl.items.map SiteInput.p)
    (sub : z.inner ⊆ x.lane sd) (len : z.keys.length = z.inner.length)
    (end_ : p ∈ upperVertices S) (range : e.point.1 ∈ Ioc p.1 r.1) :
    Aligned z false s τ (trimSlice .low e.point.1 sl).1 := by
  have down : p.1 ≤ e.l.1 := le_of_not_gt fun h =>
    (range.1.trans e.column.2).not_ge (e.edge.2.2.2 _ end_ h)
  obtain ⟨pre,v,post,shape,eq,key,low,high⟩ := locate rows pts (a:=q.a)
    (res.left.symm ▸ e.edge.1) (by rw [res.left];exact ⟨down,e.column.1.le.trans range.2⟩)
    sub (lane_nodup lane) res.first.1
  rw [res.left] at eq
  have target : bankRegs s 6 = .ptr v.cache := res.bank.1.1.trans (congrArg Word.ptr key)
  refine ⟨post,target.symm ▸ low_cut shape len ?_,clipped rows pts ?_ ?_⟩
  · intro u m h
    have same := Cached.same (τ:=τ) (a:=u) (v:=v)
      (lane.pin.caches _ (sub (by simp [shape,m]))) (lane.pin.caches _ (sub (by simp [shape]))) h
    exact (low u m).ne (congrArg Prod.fst same)
  · rw [shape];exact (List.Sublist.cons _ (List.Sublist.refl _)).trans (List.sublist_append_right ..)
  intro u
  have lt : (v.eval τ).1 < e.point.1 := eq.symm ▸ e.column.1
  rw [shape,List.mem_append,List.mem_cons]
  constructor
  · intro m
    have hu : u.eval τ ∈ upperVertices S := by
      rw [←mem_upperChain,←lane.chain.order]
      exact List.mem_map_of_mem (sub (by simp [shape,m]))
    have after_ := high _ m
    rw [eq] at after_
    exact ⟨.inr (.inr m),e.column.2.le.trans (e.edge.2.2.2 _ hu after_)⟩
  rintro ⟨m,ok⟩
  change e.point.1 ≤ (u.eval τ).1 at ok
  rcases m with m|rfl|m
  · exact (((low _ m).trans lt).not_ge ok).elim
  · exact (lt.not_ge ok).elim
  exact m

end DCH.Unified.Merger.TwoPhaseEngine.Contact
