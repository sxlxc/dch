module
public import DCH.Unified.Merger.DisjointCoreCreate.Rise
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

open Filter
open TieBookWrapper (Name Padded)
open DCH.JoinDelete.Physical (Directory)
namespace Bridge

structure Projection (x : Data) (I J : Inputs) (t : Params) : Prop where
  ok : Padded I J
  nested : ∃ a b, Rim.Nested J.left.toFinset J.right.toFinset a b
  test : Tests I.points t
  pool : ∀ v ∈ x.all, v.point ∈ activePool I.points
  lane : ∀ b, (x.lane b).map (Loc.eval t) = J.side b
  side : ∀ v ∈ x.all, v ∈ x.lane v.side
  links : x.hull ⊆ x.all
  edges : (mixed x.hull).map (evalEdge t) = (initialBridges J.left J.right).1

variable {d : Directory} {I J : Inputs} {s : Store R_core 10} {x : Data} {u : Name}
  {f h : Heap} {t : Params} {p q : Loc}

theorem projection (m : Merged d I f s x u h) :
    ∀ᶠ t in levels, Projection x I (painted t I ∅) t := by
  filter_upwards [m.geometry,m.bridges,tests I.points,seed_nested m.legal] with t g es test n
  refine ⟨g.1,n,test,?_,g.2.2.1,?_,m.body.hull,es⟩
  · intro v hv
    apply pool (I:=I) (Finset.Subset.refl _)
    rw [← (initial_sources I).1,← (initial_sources I).2,← m.sources,← m.sources,← List.map_append]
    exact List.mem_map_of_mem hv
  intro v hv
  have aux {b} (l : v ∈ x.lane b) : v ∈ x.lane v.side := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp l
    rw [((m.body.lanes b).cells i hi).1]
    exact l
  exact (List.mem_append.mp hv).elim (aux (b:=false)) (aux (b:=true))

namespace Projection
variable (z : Projection x I J t)
include z

theorem chain (b : Bool) : (x.lane b).map (Loc.eval t) = UpperChain (J.side b).toFinset :=
  (z.lane b).trans (z.ok.legal.side_canonical b)

theorem le (hp : p ∈ x.all) (hq : q ∈ x.all) :
    before p.point q.point = true ↔ (p.eval t).1 ≤ (q.eval t).1 := by
  simp [before,(MergerInit.signs (z.test.x _ (z.pool _ hp) _ (z.pool _ hq))).2,
    sub_pos,Loc.eval]

theorem member (hp : p ∈ x.all) : p.eval t ∈ (J.side p.side).toFinset := by
  rw [← z.lane]
  exact List.mem_toFinset.mpr (List.mem_map_of_mem (z.side p hp))

theorem proper (link : (p,q) ∈ mixed x.hull) :
    let S := (J.side p.side).toFinset
    let T := (J.side q.side).toFinset
    ∃ a b : Point, Proper S T (p.eval t) (q.eval t) a b ∧
      (p.eval t).1 ≤ a.1 ∧ b.1 ≤ (q.eval t).1 := by
  obtain ⟨hp,hq,diff⟩ := mixed_mem link
  have left := z.member (z.links hp)
  have right := z.member (z.links hq)
  have mem := List.mem_map_of_mem (f:=evalEdge t) link
  rw [z.edges] at mem
  have adj := ((initialBridges_correct J z.ok.legal (p.eval t) (q.eval t)).mp mem).1
  obtain ⟨_,_,n⟩ := z.nested
  have pair : (J.side p.side).toFinset ∪ (J.side q.side).toFinset = J.points := by
    rw [diff];cases p.side <;> simp [Inputs.side,Inputs.points,Finset.union_comm]
  have sep : Disjoint (J.side p.side).toFinset (J.side q.side).toFinset := by
    rw [diff];cases p.side
    · exact z.ok.apart
    exact z.ok.apart.symm
  rw [← pair] at adj
  obtain ⟨a,b,ev⟩ := event (by rw [pair];exact z.ok.general) sep adj left right
  obtain ⟨_,_,lo,_,hi,_⟩ := ev.sources adj left right
  refine ⟨a,b,?_,lo,hi⟩
  rw [diff] at ev ⊢
  cases side : p.side
  · rw [side] at ev;exact west n ev
  rw [side] at ev;exact east n ev

end Projection
end Bridge

end DCH.Unified.Merger.DisjointCoreCreate
