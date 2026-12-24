module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.DisjointCoreBack.HitBalance
public import DCH.Unified.Merger.DisjointCoreBack.Labels
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack.HitBalance
open DCH.Merger DisjointCore DisjointCoreCreate PerturbCmp SymbolicCreate
open scoped Classical

variable {x : Data} {d : Bool} {tab : IncidentTable} {J : Inputs} {t : Params}

/-- An effective shortcut cannot be an ordinary edge. All vertices are
on or below that edge's supporting line. -/
private theorem separate (dir : BareDirection t J x d) (legal : J.Legal)
    {c : Cut} (m : c ∈ x.cuts d) (p : Bridge.Consecutive (x.lane d) c.left c.right) : False := by
  let k : Shortcut := ⟨c.left.eval t,c.right.eval t,dir.valid _ m⟩
  have member : k ∈ x.family t d := List.mem_toFinset.mpr
    (List.mem_filterMap.mpr ⟨c,m,SymShortcut.evalOption_eq_some rfl rfl⟩)
  obtain ⟨v,mv,below⟩ := (dir.active _ member).1
  exact below.not_ge (upperEdge_support (p.eval (dir.source.trans (legal.side_canonical d))) _
    (subset_upperClosure _ (upperVertices_subset _ mv)))

theorem unique (nd : ((x.cuts d).map Cut.addr).Nodup)
    (dir : BareDirection t J x d) (legal : J.Legal) : Unique x d := by
  rintro (v|c) m (w|k) n a b h g
  · exact congrArg Sum.inl (h.1.symm.trans g.1)
  · obtain ⟨rfl,rfl⟩ := g
    exact (separate dir legal (c:=k) (by simpa [slots] using n) h.2).elim
  · obtain ⟨rfl,rfl⟩ := h
    exact (separate dir legal (c:=c) (by simpa [slots] using m) g.2).elim
  have mc : c ∈ x.cuts d := by simpa [slots] using m
  have mk : k ∈ x.cuts d := by simpa [slots] using n
  have eq : c.symbolic = k.symbolic := by
    obtain ⟨rfl,rfl⟩ := h
    obtain ⟨l,r⟩ := g
    simp [Cut.symbolic, l, r]
  obtain ⟨_,_,_,_,_,_,_,_,⟨v,mv,mark⟩,_⟩ := dir.brackets c mc
  have above := (dir.owners v mv c mc).mp mark
  rw [eq] at above
  exact congrArg Sum.inr (List.inj_on_of_nodup_map nd mc mk
    (Option.some.inj (mark.symm.trans ((dir.owners v mv k mk).mpr above))))

theorem oriented (nd : ∀ d, ((x.cuts d).map Cut.addr).Nodup)
    (cert : BareCertificate t J x) (legal : J.Legal)
    (hits : HitIndex x tab) (full : Complete x tab) :
    ∀ d, ∀ s ∈ x.archive d, ∀ b ∈ [s.lo,s.hi], b.kind = .established →
      ∀ l ∈ b.line, ∀ a ∈ l.hitA, ∀ c ∈ l.hitB,
        x.segment (!d) a a c ∨ ∃ k ∈ x.cuts (!d), k.left = a ∧ k.right = c := by
  intro d s m b e k l o a u c v
  have all_ := indexed hits full (unique (nd (!d)) (cert.directions (!d)) legal)
  rw [Bool.not_not] at all_
  obtain ⟨i,n,_,r,p,f,g,y,z,h⟩ := all_ s m b e ⟨k,l,o,a,u,c,v,trivial⟩
  obtain rfl := Option.some.inj (o.symm.trans p)
  obtain rfl := Option.some.inj (u.symm.trans g)
  obtain rfl := Option.some.inj (v.symm.trans z)
  cases i with
  | inl w => exact .inl ⟨rfl,h.2⟩
  | inr q => exact .inr ⟨q,by simpa [slots] using n,h.1.symm,h.2.symm⟩

end DCH.Unified.Merger.DisjointCoreBack.HitBalance
