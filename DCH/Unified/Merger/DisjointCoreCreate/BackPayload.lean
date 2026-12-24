module
public import DCH.Unified.Merger.DisjointCoreCreate.BackSlice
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

open Bridge SymbolicCreate Archive Anchors Set
namespace Back

variable {t : Params} {I J : Inputs} {x : Data} {d : Bool} {p q : Loc} {a b : EndSpec}
  {g : SymGap} {xs ys vs : List Loc} {h : Heap}

theorem closed {l r : ℝ}
    (lo : ∀ v ∈ xs, X t v < l) (hi : ∀ v ∈ ys, r < X t v)
    (inside : ∀ v ∈ vs, X t v ∈ Icc l r) :
    closedPart ((xs++vs++ys).map (Loc.eval t)) l r = vs.map (Loc.eval t) := by
  let test := fun z : Point => decide (z.1 ∈ Icc l r)
  have no : (xs.map (Loc.eval t)).filter test = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro z m;obtain ⟨v,n,rfl⟩ := List.mem_map.mp m
    exact Bool.eq_false_iff.mp <| decide_eq_false (fun (e : X t v ∈ Icc l r) => (lo v n).not_ge e.1)
  have off : (ys.map (Loc.eval t)).filter test = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro z m;obtain ⟨v,n,rfl⟩ := List.mem_map.mp m
    exact Bool.eq_false_iff.mp <| decide_eq_false (fun (e : X t v ∈ Icc l r) => (hi v n).not_ge e.2)
  have on_ : (vs.map (Loc.eval t)).filter test = vs.map (Loc.eval t) := by
    apply List.filter_eq_self.mpr
    intro z m;obtain ⟨v,n,rfl⟩ := List.mem_map.mp m
    exact decide_eq_true (inside v n)
  change List.filter test _ = _
  rw [List.map_append,List.map_append,List.filter_append,List.filter_append,no,off,on_,
    List.nil_append,List.append_nil]

structure Window (I : Inputs) (x : Data) (d : Bool) (g : SymGap) (a b : EndSpec)
    (p q : Loc) (vs : List Loc) : Prop where
  low : Spec I x d false g.lo a p
  high : Spec I x d true g.hi b q
  sub : vs.Sublist (x.lane d)
  slice : ∃ xs ys, x.lane d = xs++vs++ys ∧ (vs++ys).head? = some a.vertex ∧
    (xs++vs).getLast? = some b.vertex
  points : ∀ {J t}, Projection x I J t → vs.map (Loc.eval t) =
    closedPart (UpperChain (J.side d).toFinset) (g.lo.evalX t) (g.hi.evalX t)

theorem payload (pr : Projection x I J t) (body : Assembled x h)
    (l : Spec I x d false g.lo a p) (r : Spec I x d true g.hi b q) (width : Anchors.lt t g) :
    ∃ vs, Window I x d g a b p q vs ∧ Payload.Path h (.ptr p.addr) (.ptr q.addr) vs := by
  obtain ⟨xs,us,one,lo,hl,low⟩ := l.cut
  obtain ⟨ws,ys,two,hi,hr,high⟩ := r.cut
  have apart (v) (m : v ∈ xs) (n : v ∈ ys) : False :=
    ((low pr).1 v m : X t v < g.lo.evalX t).asymm
      ((width : g.lo.evalX t < g.hi.evalX t).trans ((high pr).2 _ n))
  obtain ⟨vs,rfl,rfl⟩ := splice (one.symm.trans two) apart
  have walk := Payload.path_at body two
  rw [lo,hi] at walk
  refine ⟨vs,⟨l,r,?_,?_,?_⟩,walk⟩
  · rw [two];exact (List.sublist_append_right xs vs).trans (List.sublist_append_left ..)
  · exact ⟨_,_,two,hl,hr⟩
  intro J t z
  obtain ⟨left,middle⟩ := low z
  obtain ⟨inside,right⟩ := high z
  rw [← z.chain d,two]
  exact (closed left right (vs:=vs) (fun v m =>
    ⟨middle v (List.mem_append_left _ m),inside v (List.mem_append_right _ m)⟩)).symm

end Back
end DCH.Unified.Merger.DisjointCoreCreate
