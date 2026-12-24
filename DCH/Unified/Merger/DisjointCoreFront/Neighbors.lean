module
public import DCH.Unified.Merger.DisjointCoreFront.Pivot
public import DCH.Unified.Merger.DisjointCoreFront.Sources
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete DisjointCore PerturbCmp
open MergerReplace.Search (atAddr model)
open TieBookWrapper (Heap Row)
open scoped Classical

variable {x : Data} {I J : Inputs} {K G : Finset Point} {u : Point → ℕ} {a : Anchors}
  {b low : Bool} {p : Point} {xs : List Point}

theorem simple_source (l : Logical x I K u) (b : Bool) :
    ((x.lane b).map Loc.point).Nodup := by
  obtain ⟨t,pad,cert,_⟩ := l.geometry.exists
  apply List.Nodup.of_map (TaggedPoint.eval t)
  rw [List.map_map]
  change ((x.lane b).map (Loc.eval t)).Nodup
  rw [(cert.directions b).source,pad.legal.side_canonical]
  exact (upperChain_increasing _).imp (fun h e => h.ne (congrArg Prod.fst e))

structure Neighbors (x : Data) (b : Bool) (a : Anchors) (v w : Loc) : Prop where
  span : ∃ pre post, x.lane b = pre ++ v :: a.pivot :: w :: post
  lo : a.loLoc = .ptr v.addr
  hi : a.hiLoc = .ptr w.addr
  left : a.loSearch = .ptr v.node
  right : a.hiSearch = .ptr w.node

theorem locate_neighbors (l : Logical x I K u) (located : Located x b a)
    (edit : PerturbedEdit I K b p xs J G low) (pt : a.pivot.point = real K b p) :
    ∃ v w, Neighbors x b a v w := by
  obtain ⟨i,hi,piv,left,right,west,east⟩ := located.source
  obtain ⟨_,pre,post,hl,hr,old,_⟩ := edit.sources
  have eq := (l.sources b).trans old
  have len := congrArg List.length eq
  simp only [List.length_map,List.length_append,List.length_cons] at len
  have pos : i = pre.length := by
    apply (simple_source l b).getElem_inj_iff (hi:=by simpa using hi)
      (hj:=by rw [List.length_map];omega) |>.mp
    rw [List.getElem_map,piv,pt]
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem,eq,List.getElem?_append_right le_rfl]
    simp
  have last : i+1 < (x.lane b).length := by omega
  have first : i-1 < (x.lane b).length := by omega
  have nz : 0 < i := by omega
  let vs := x.lane b
  refine ⟨vs[i-1],vs[i+1],⟨vs.take (i-1),vs.drop (i+2),?_⟩,?_,?_,?_,?_⟩
  · have h₁ : vs.drop (i-1) = vs[i-1] :: vs.drop i := by
      rw [List.drop_eq_getElem_cons first,show i-1+1=i by omega]
    have h₂ : vs.drop i = vs[i] :: vs.drop (i+1) := List.drop_eq_getElem_cons hi
    have h₃ : vs.drop (i+1) = vs[i+1] :: vs.drop (i+2) := List.drop_eq_getElem_cons last
    have e := List.take_append_drop (i-1) vs
    rw [h₁,h₂,h₃,show vs[i] = a.pivot from piv] at e
    exact e.symm
  · rw [left,prev,List.getLast?_eq_getElem?,List.length_take,List.length_map,
      min_eq_left hi.le,List.getElem?_take_of_lt (by omega)]
    simp [first,vs,optPtr]
  · simp [right,next,last,vs,optPtr]
  · simp [west,show i ≠ 0 by omega,addr,nodes,atAddr,first,vs]
  have ne : i+1 ≠ (path x b).length := by simpa [path,model] using last.ne
  simp [east,ne,addr,nodes,atAddr,last,vs]

end DCH.Unified.Merger.DisjointCoreFront
