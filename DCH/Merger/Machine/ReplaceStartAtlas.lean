module

public import DCH.Merger.Machine.ReplaceStartFacing

/-! The ghost interpretation of the two slots at every source handle.
An endpoint has at most one incoming and one outgoing crossing. The
real writes run over the matches, in order, without doing a lookup. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean
open scoped Classical



namespace Startup

namespace Matching
variable {I : Inputs} {xs : List Cell} {z : Tagged} {zs : List Tagged}

variable {t : Leads} {ms : List Match} {v w : Match} {g : Bool} {q : Point}

variable {d : Bool} {c : Cell}

private theorem side_eq (ex : exclusive I) {d f : Bool}
    (x : q∈(I.side d).toFinset) (y : q∈(I.side f).toFinset) : d=f := by
  cases d <;> cases f
  · rfl
  · exact False.elim (Finset.disjoint_left.mp ex x y)
  · exact False.elim (Finset.disjoint_left.mp ex y x)
  · rfl

theorem Match.Valid.contents (a : v.Valid I t) (rows : Shared I t)
    (ok : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I) (src : c∈t.source d)
    (hit : (v.tip g).point=c.point) :
    (v.payload g).Valid (I.side d).toFinset (I.side (!d)).toFinset c.point g ∧
    (v.payload g).facing∈t.source d ∧ (v.payload g).other∈t.source (!d) ∧
    (v.payload g).contact∈t.source (!d) := by
  obtain ⟨p,x,y⟩ := a.facing gp ex
  have own := rows.point ok src
  rw [←hit] at own ⊢
  cases g
  · have eq := side_eq ex own p.stop
    rw [eq,Bool.not_not]
    exact ⟨⟨p.start,p.adj,p.event⟩,y,x,rows.identified ok ex a.start p.start⟩
  · have eq := side_eq ex own p.start
    rw [eq]
    exact ⟨⟨p.stop,p.adj,p.event⟩,x,y,rows.identified ok ex a.stop p.stop⟩

namespace Schedule

variable (s : Schedule I t ms)

def slot (ms : List Match) (q : Point) (g : Bool) : Option Data :=
  if h : ∃v∈ms,(v.tip g).point=q then some (h.choose.payload g) else none

include s in
theorem slot_iff {a : Data} :
    slot ms q g=some a ↔ ∃v∈ms,(v.tip g).point=q ∧ v.payload g=a := by
  unfold slot
  split
  next h =>
    obtain ⟨m,e⟩ := h.choose_spec
    constructor
    · intro x
      exact ⟨_,m,e,Option.some.inj x⟩
    · rintro ⟨v,mv,hv,rfl⟩
      rw [s.unique m mv (e.trans hv.symm)]
  next no =>
    exact ⟨fun e => (by cases e),fun ⟨_,m,h,_⟩ => False.elim (no ⟨_,m,h⟩)⟩

include s in
theorem fill (m : v∈ms) (g : Bool) :
    slot ms (v.tip g).point g=some (v.payload g) := s.slot_iff.mpr ⟨_,m,rfl,rfl⟩

include s in
theorem covers {q p : Point}
    (mix : if g then Mixed I.left.toFinset I.right.toFinset q p else Mixed I.left.toFinset I.right.toFinset p q)
    (adj : if g then Adjacent (upperVertices I.points) q p else Adjacent (upperVertices I.points) p q) :
    ∃r∈slot ms q g,r.contact.point=p := by
  cases g
  · obtain ⟨v,m,x,y⟩ := s.cover (l:=p) (r:=q) adj mix
    rw [←y]
    exact ⟨_,s.fill m false,x⟩
  · obtain ⟨v,m,x,y⟩ := s.cover (l:=q) (r:=p) adj mix
    rw [←x]
    exact ⟨_,s.fill m true,y⟩

def atlas (s : Schedule I t ms) (rows : Shared I t) : Atlas I t.source where
  data := slot ms
  genuine _ _ m _ _ h := by
    obtain ⟨v,mv,x,rfl⟩ := s.slot_iff.mp h
    exact ((s.valid v mv).contents rows s.ok s.gp s.ex m x).1
  members _ _ m _ _ h := by
    obtain ⟨v,mv,x,rfl⟩ := s.slot_iff.mp h
    exact ((s.valid v mv).contents rows s.ok s.gp s.ex m x).2
  covers _ _ _ _ _ _ mix adj := s.covers mix adj

end Schedule

end Matching

end Startup

end DCH.Merger.Physical.PaperReplace
