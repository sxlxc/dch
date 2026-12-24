module
public import DCH.Unified.Merger.DisjointCoreCreate.BackCursor
public import DCH.Unified.Merger.DisjointCoreCreate.RayAgreement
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

open Bridge MergerInit MergerInit.Ray SymbolicCreate Anchors
namespace Back
variable {xs ys vs : List TaggedPoint} {m : Marker} {p q : TaggedPoint}

/-- Keep the original splitting position of the origin and the two sliders at
the instant the marker was emitted. Both sliders still span the opposite lane. -/
theorem trace_node (pre : List TaggedPoint) (l r c : Slider)
    (hit : m ∈ Ray.trace l r (Ray.origins pre.getLast? c xs)) :
    ∃ a v b, ∃ g k : Slider, pre ++ xs = a ++ v::b ∧ g.all = l.all ∧ k.all = r.all ∧
      m = ⟨.point v,(shoot false v b.head? g).1,(shoot true v a.getLast? k).1⟩ := by
  induction xs generalizing pre l r c with
  | nil => simp [Ray.origins,Ray.trace] at hit
  | cons v xs ih =>
    have tail (g k : Slider) (u : g.all = l.all) (w : k.all = r.all)
        (mem : m ∈ Ray.trace g k (Ray.origins (some v) (Ray.advance v c) xs)) :
        ∃ a p b, ∃ i j : Slider, pre ++ v::xs = a ++ p::b ∧ i.all = l.all ∧ j.all = r.all ∧
          m = ⟨.point p,(shoot false p b.head? i).1,(shoot true p a.getLast? j).1⟩ := by
      have tl := ih (pre++[v]) g k (Ray.advance v c) (by simpa using mem)
      obtain ⟨a,p,b,i,j,e,s,t,z⟩ := tl
      exact ⟨_,_,_,_,_,by simpa using e,s.trans u,t.trans w,z⟩
    simp only [Ray.origins] at hit
    split at hit
    · rw [Ray.trace,List.mem_cons] at hit
      rcases hit with e|n
      · exact ⟨pre,v,xs,l,r,rfl,rfl,rfl,e⟩
      exact tail _ _ (shoot_all ..) (shoot_all ..) n
    exact tail _ _ rfl rfl hit

theorem sides {a b : List TaggedPoint} (nd : vs.Nodup)
    (e : vs = a ++ p::b) (f : vs = xs ++ p::ys) : a = xs ∧ b = ys := by
  have idx {u v : List TaggedPoint} (h : vs = u++p::v) : vs.idxOf p = u.length := by
    have fresh : p ∉ u := by
      rw [h] at nd
      exact fun hp => (List.nodup_append.mp nd).2.2 _ hp _ List.mem_cons_self rfl
    rw [h,List.idxOf_append_of_notMem fresh,List.idxOf_cons_self,Nat.add_zero]
  obtain ⟨rfl,h⟩ := List.append_inj (e.symm.trans f) ((idx e).symm.trans (idx f))
  exact ⟨rfl,(List.cons.inj h).2⟩

theorem slider {I : Inputs} {x : Data} {d hi : Bool} {p q : Loc}
    (src : Sources I x) (nd : ((x.lane d).map Loc.point).Nodup)
    (mem : m ∈ greedy none (Ray.stream I d)) (e : Consecutive (x.lane d) p q)
    (orig : m.origin = .point (endpoint hi p q).point) :
    ∃ c : Slider, (x.lane (!d)).map Loc.point = c.all ∧
      (if hi then m.left else m.right) = answer p.point q.point c := by
  have n := (greedy_sub none _).subset mem
  rw [Ray.stream,markers,← src,← src] at n
  obtain ⟨a,v,b,g,k,h,l,r,rfl⟩ := trace_node [] _ _ _ n
  change (x.lane d).map Loc.point = a ++ v::b at h
  have eq := SymX.point.inj orig
  subst v
  obtain ⟨us,ws,pair⟩ := e
  have path := congrArg (List.map Loc.point) pair
  rw [List.map_append,List.map_cons,List.map_cons] at path
  cases hi
  · have at_ : (x.lane d).map Loc.point = (us.map Loc.point ++ [p.point]) ++ q.point::ws.map Loc.point :=
      by simpa using path
    obtain ⟨rfl',_⟩ := sides nd h at_
    rw [rfl',show (us.map Loc.point ++ [p.point]).getLast? = some p.point by simp]
    exact ⟨Ray.seek (Ray.test true p.point q.point) k,(seek_all .. |>.trans r).symm,rfl⟩
  obtain ⟨_,eq⟩ := sides nd h path
  rw [eq]
  exact ⟨Ray.seek (Ray.test false p.point q.point) g,(seek_all .. |>.trans l).symm,rfl⟩

end Back

end DCH.Unified.Merger.DisjointCoreCreate
