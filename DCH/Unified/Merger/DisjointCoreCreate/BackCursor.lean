module
public import DCH.Unified.Merger.DisjointCoreCreate.BackResolve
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

open Bridge Payload
namespace Back

def X (t : Params) (p : Loc) := (p.eval t).1
def Sorted (t : Params) (vs : List Loc) := vs.Pairwise (fun p q => X t p < X t q)

def Cursor (t : Params) (vs : List Loc) (w : Word) (z : ℝ) (n : ℕ) :=
  ∃ a b, vs = a++b ∧ last a = w ∧ a.length = n ∧ ∀ u ∈ b, z < X t u

variable {t : Params} {x : Data} {I J : Inputs} {vs : List Loc} {p q : Loc} {d : Bool}
  {h : Heap} {w : Word} {z y : ℝ} {n : ℕ}

theorem sorted (pr : Projection x I J t) (d : Bool) : Sorted t (x.lane d) := by
  have ord := upperChain_increasing (J.side d).toFinset
  rw [← pr.chain d,List.pairwise_map] at ord
  exact ord

theorem nodup (ord : Sorted t vs) : (vs.map Loc.point).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  exact ord.imp (fun {a b} h e => h.ne (congrArg (fun p : TaggedPoint => (p.eval t).1) e))

theorem Cursor.lower (a : Cursor t vs w z n) (le : y ≤ z) : Cursor t vs w y n := by
  obtain ⟨l,r,e,k,u,h⟩ := a
  exact ⟨_,_,e,k,u,fun p m => le.trans_lt (h p m)⟩

theorem start (t : Params) (vs : List Loc) (z : ℝ) :
    Cursor t vs (last vs) z vs.length :=
  ⟨vs,[],(List.append_nil _).symm,rfl,rfl,by simp⟩

theorem Cursor.seek (a : Cursor t (x.lane d) w z n) (lane_ : Lane x h d)
    (ord : Sorted t (x.lane d)) (m : p ∈ x.lane d) (lo : X t p ≤ z)
    (stop : ∀ q ∈ x.lane d, X t p < X t q → z < X t q) :
    ∃ k r, Reaches h p w k ∧ Cursor t (x.lane d) (.ptr p.addr) z r ∧ k+r = n := by
  obtain ⟨xs,ys,eq,rfl,rfl,above⟩ := a
  rw [eq,List.mem_append] at m
  obtain ⟨l,u,rfl⟩ := List.append_of_mem (m.resolve_right (fun e => lo.not_gt (above p e)))
  have act := walk (xs:=l) (ys:=u) (zs:=ys) (v:=p) lane_ (nodup ord) (by simpa using eq)
  rw [List.append_assoc,List.singleton_append] at act
  rw [eq,Sorted,List.pairwise_append] at ord
  have less := (List.pairwise_cons.mp (List.pairwise_append.mp ord.1).2.1).1
  refine ⟨_,(l++[p]).length,act,⟨l++[p],u++ys,by simp [eq],by simp [Payload.last,optPtr],rfl,?_⟩,
    by simp;omega⟩
  intro q hq
  rcases List.mem_append.mp hq with m|m
  · exact stop q (by rw [eq];simp [m]) (less q m)
  exact above _ m

theorem pair_stop (ord : Sorted t vs) (adj : Consecutive vs p q) (le : z < X t q) :
    ∀ a ∈ vs, X t p < X t a → z < X t a := by
  obtain ⟨xs,ys,rfl⟩ := adj
  obtain ⟨_,rest,h⟩ := List.pairwise_append.mp ord
  intro a m lt
  rcases List.mem_append.mp m with m|m
  · exact (lt.asymm (h a m _ List.mem_cons_self)).elim
  rcases List.mem_cons.mp m with rfl|m
  · exact (lt_irrefl _ lt).elim
  rcases List.mem_cons.mp m with rfl|m
  · exact le
  exact le.trans ((List.pairwise_cons.mp (List.pairwise_cons.mp rest).2).1 _ m)

end Back
end DCH.Unified.Merger.DisjointCoreCreate
