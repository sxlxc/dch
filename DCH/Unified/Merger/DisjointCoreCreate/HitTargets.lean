module
public import DCH.Unified.Merger.DisjointCoreCreate.HitLimit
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

open Bridge SymbolicCreate
namespace Capacity
variable {x : Data} {I J : Inputs} {b : Bool} {t : Params} {v : Loc} {root : ℕ} {h : Heap}

theorem full (ev : ∀ b, Evidence x J t b) (graph : Graph x root h) (n : v ∈ x.lane b) :
    Hits.log x.both v = Hits.log (x.archive (!b)) v := by
  have empty : Hits.log (x.archive b) v = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i mem
    obtain ⟨z,k,_,hit⟩ := mem_hitList.mp mem
    have no (d : BoundRec) (m : d ∈ [z.lo,z.hi]) (h : d.hits (fun a _ => a = v)) : False := by
      have other := (edge (ev b) k m h).1
      cases b
      · exact (Placement.distinct graph).2.2 n other
      exact (Placement.distinct graph).2.2 other n
    exact hit.elim (no _ (by simp)) (no _ (by simp))
  rw [Data.both,Hits.append]
  cases b <;> simp [empty]

theorem segment (ev : ∀ b, Evidence x J t b) (graph : Graph x root h) (n : v ∈ x.lane b) :
    Hits.log x.both v = hitList (x.archive (!b)) (x.segment b v) := by
  rw [full ev graph n]
  apply List.flatMap_congr
  intro z m
  have eq (d : BoundRec) (mem : d ∈ [z.lo,z.hi]) :
      d.hits (fun a _ => a = v) ↔ d.hits (x.segment b v) := by
    constructor
    · intro hit
      simpa only [Bool.not_not] using (edge (ev (!b)) m mem hit).2
    rintro ⟨k,l,lk,a,one,w,two,rfl,_⟩
    exact ⟨k,l,lk,a,one,w,two,rfl⟩
  simp only [List.filterMap_cons,List.filterMap_nil,eq z.lo (by simp),eq z.hi (by simp)]

/-- The retained two-ended hits all have consecutive endpoints. An effective
shortcut cannot have those endpoints since their support bounds every vertex. -/
theorem shortcut (ev : ∀ b, Evidence x J t b) (pr : Projection x I J t)
    (cert : Certificate t J x) {c : Cut} (n : c ∈ x.cuts b) :
    hitList (x.archive (!b)) c.edge = [] := by
  let k : Shortcut := ⟨c.left.eval t,c.right.eval t,(cert.directions b).valid _ n⟩
  have member : k ∈ x.family t b := List.mem_toFinset.mpr
    (List.mem_filterMap.mpr ⟨c,n,SymShortcut.evalOption_eq_some rfl rfl⟩)
  obtain ⟨p,mp,below⟩ := ((cert.directions b).active _ member).1
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i mem
  obtain ⟨z,nz,_,hit⟩ := mem_hitList.mp mem
  have no (d : BoundRec) (m : d ∈ [z.lo,z.hi]) (h : d.hits c.edge) : False := by
    obtain ⟨est,l,lk,a,one,w,two,rfl,rfl⟩ := h
    obtain ⟨v,e,_,pair⟩ := routes (ev (!b)) nz d m est _ lk
    obtain rfl := Option.some.inj (e.symm.trans one)
    have adj := pair _ two
    rw [Bool.not_not] at adj
    exact below.not_ge (upperEdge_support (adj.eval (pr.chain b)) _
      (subset_upperClosure _ (upperVertices_subset _ mp)))
  exact hit.elim (no _ (by simp)) (no _ (by simp))

end Capacity

end DCH.Unified.Merger.DisjointCoreCreate
