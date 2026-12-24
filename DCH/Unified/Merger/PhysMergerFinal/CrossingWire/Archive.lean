module
public import DCH.Unified.Merger.PhysMergerFinal.CrossingWire.Anchor
public import DCH.Unified.Merger.PhysMergerFinal.CrossingWire.Geometry

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.CrossingWire
open PointerMachine HeapFrame DCH.Unified.JoinDelete DisjointCore DisjointCoreBack
open TieBookWrapper (Heap Row)
open DisjointCoreCreate
open scoped Classical

theorem Edges.emptyPayload (q : Edges) (i : ℕ) :
    Payload.Sealed (q.site i).handle (q.site i).entries (q.site i).splitterPhi (q.site i).storage := by
  refine ⟨.inl ⟨rfl,rfl,rfl,rfl⟩,?_,?_,?_,by simp [Edges.site]⟩
  · intro j eq
    simp [Edges.site] at eq
  · intro j r lk
    simp [Edges.site] at lk
  simp [Payload.Targets,Edges.site,SiteData.entries]

theorem Inventory.boundStored {s : WireStore} {d c f : Heap} {ps : List Item}
    (a : Inventory s d c f ps) {p : Item} (m : p ∈ ps) {x : Data}
    (ma : p.edges.a ∈ x.all) (mb : p.edges.b ∈ x.all)
    (mc : p.edges.c ∈ x.all) (md : p.edges.d ∈ x.all) (b : Bool) :
    (p.site.endAt b).stored x s.heap := by
  have vertex : (p.site.endAt b).vertex ∈ x.all := by
    cases b <;> cases east : p.edges.east <;>
      simpa [Item.site,Edges.site,Edges.source,Edges.target,SiteData.endAt,east] using
        (by first | exact ma | exact mc | exact md | exact mb)
  refine ⟨vertex,a.split.read ((a.descriptors m).1 b),?_⟩
  intro l n
  have rows := (a.descriptors m).2 b l n
  cases b <;> by_cases e : p.edges.east = true <;>
    simp [Item.site,Edges.site,SiteData.endAt,e] at n <;> subst l
  all_goals exact ⟨by assumption,by assumption,a.split.read rows,.inl ⟨rfl,by simp⟩,by simp⟩

theorem Edges.ownerAt (q : Edges) {x : Data} {l r : Loc} (i k : ℕ)
    (side : q.source.side = l.side)
    (partner : Bridge.Partner x l r q.source (if q.east then q.d else q.b)
      (if q.east then q.a else q.c) q.target) :
    let s := q.site i
    let o : OwnerRec := ⟨k,l,r,q.source,q.target⟩
    Bridge.OwnerAt x (s.assign o) o := by
  intro s o
  refine ⟨rfl,side,rfl,?_⟩
  cases e : q.east
  · refine ⟨⟨i+1,q.c,q.d,none,none,none⟩,⟨i,q.a,q.b,none,none,none⟩,?_,?_,
      rfl,rfl,rfl,rfl,?_,?_,?_⟩
    · simp [s,Edges.site,SiteData.assign,e]
    · simp [s,Edges.site,SiteData.assign,e]
    · simp [o,Edges.target,e]
    · simp [o,Edges.source,e]
    simpa [o,e] using partner
  refine ⟨⟨i,q.a,q.b,none,none,none⟩,⟨i+1,q.c,q.d,none,none,none⟩,?_,?_,
    rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · simp [s,Edges.site,SiteData.assign,e]
  · simp [s,Edges.site,SiteData.assign,e]
  · simp [o,Edges.target,e]
  · simp [o,Edges.source,e]
  simpa [o,e] using partner

/-- Once the owner is installed, the vacant header has all the local
archive facts for a crossing, including its empty splitter payload. -/
theorem crossing_facts {x : Data} {h : Heap} {p : Item} {o : OwnerRec}
    (lo : p.site.lo.stored x h) (hi : p.site.hi.stored x h)
    (row : h.lookup o.addr = some (ownerRow o p.site.addr))
    (owner : Bridge.OwnerAt x (p.site.assign o) o) :
    Log.Facts x p.site.polarity h (p.site.assign o) := by
  refine ⟨lo,hi,rfl,?_,by simp [SiteData.assign,Item.site,Edges.site],
    ?_,⟨0,rfl⟩,p.edges.emptyPayload p.base,?_,?_⟩
  · intro v eq
    have e : o = v := Option.some.inj eq
    subst v
    exact ⟨row,owner⟩
  · intro h
    simp [SiteData.assign] at h
  · intro i r lk
    simp [SiteData.assign,Item.site,Edges.site] at lk
  simp [siteReserve,SiteData.assign,Item.site,Edges.site]

end DCH.Unified.Merger.PhysMergerFinal.CrossingWire
