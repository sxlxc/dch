module
public import DCH.Unified.Merger.DisjointCoreFront.Lost
public import DCH.Unified.Merger.DisjointCoreFront.Locate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete DisjointCore
open TieBookWrapper (Heap)
open scoped Classical

variable {x : Data} {I : Inputs} {H : Finset Point} {u : Point → ℕ} {r : ℕ}
  {h : Heap} {lo v hi : Loc} {o : OwnerRec} {z : SiteData}

theorem crossing_covers (l : Logical x I H u) (m : z ∈ x.both) (own : z.owner = some o)
    (hit : o ∈ crossingOwners x lo v hi) : covers z lo ∨ covers z v ∨ covers z hi := by
  obtain ⟨_,c⟩ := l.cert.exists
  obtain ⟨b,n⟩ : ∃ b, z ∈ x.archive b := by
    rcases List.mem_append.mp m with a|a
    · exact ⟨false,a⟩
    exact ⟨true,a⟩
  obtain ⟨_,_,left,right,_⟩ := (c.directions b).crossings z n o own
  simp only [crossingOwners,Finset.mem_union,bySource,Finset.mem_filter] at hit
  simp only [covers,List.mem_cons,left,right]
  rcases hit with ((⟨_,e⟩|⟨_,e⟩)|(⟨_,e⟩|⟨_,e⟩))
  · exact .inl (.inl e.symm)
  · exact .inr (.inl (.inl e.symm))
  · exact .inr (.inl (.inr (.inl e.symm)))
  exact .inr (.inr (.inr (.inl e.symm)))

/-- The incidence certificate guarantees at least one actual starting
pointer for each local crossing. The named header may be a different
covering site if the vertex is shared. -/
theorem crossing_has_incident (g : Graph x r h) (l : Logical x I H u) (full : x.Anchored)
    (hit : o ∈ crossingOwners x lo v hi) :
    ∃ p ∈ [lo,v,hi], ∃ s ∈ x.both, p.incident = some s.addr ∧
      (s.lo.vertex.addr = p.addr ∨ s.hi.vertex.addr = p.addr ∨ p ∈ s.inner) := by
  have mem : o ∈ owners x := by
    simp only [crossingOwners,Finset.mem_union,bySource,Finset.mem_filter,List.mem_toFinset] at hit
    tauto
  obtain ⟨z,m,own⟩ := List.mem_filterMap.mp mem
  have cover := crossing_covers l m own hit
  obtain ⟨p,n,k⟩ : ∃ p ∈ [lo,v,hi], covers z p := by
    rcases cover with a|a|a
    · exact ⟨lo,by simp,a⟩
    · exact ⟨v,by simp,a⟩
    exact ⟨hi,by simp,a⟩
  obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp (full z m p k)
  obtain ⟨b,nz⟩ : ∃ b, z ∈ x.archive b := by
    rcases List.mem_append.mp m with a|a
    · exact ⟨false,a⟩
    exact ⟨true,a⟩
  have pm : p ∈ x.all := by
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp nz
    obtain ⟨_,a,d,_⟩ := (g.resident b).rows j hj
    rcases List.mem_cons.mp k with rfl|tail
    · exact a.1
    rcases List.mem_cons.mp tail with rfl|inner
    · exact d.1
    exact inAll (((g.resident b).trees _ (List.getElem_mem hj)).1.subset inner)
  obtain ⟨s,ms,rfl,meets⟩ := g.incident _ pm i e
  exact ⟨p,n,s,ms,e,meets⟩

end DCH.Unified.Merger.DisjointCoreFront
