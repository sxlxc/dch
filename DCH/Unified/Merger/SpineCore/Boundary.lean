module
public import DCH.Unified.Merger.SpineCore.FirstBridge
public import DCH.Unified.Merger.DisjointCoreWindow.HistoricalPair
public import DCH.Unified.Merger.DisjointCore.Crossing
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open Rim Set Overlay Historical Exchange Seeding DisjointCoreWindow

variable {S T : Finset Point} {H : Finset Shortcut} {tab : CandidateTable S}
  {p q : SiteEnd S T H} {r : Record tab T H} {J : Inputs} {x : Data} {τ : Params}

/-- Even a suspended cell ends strictly after the crossing starting its streak. -/
theorem after_start (cells : HeldSites tab p q) (mem : r ∈ stored cells) :
    p.point.1 < r.hi.point.1 := by
  induction cells with
  | done => cases mem
  | step c _ ih =>
    rcases List.mem_cons.mp mem with rfl|m
    · exact c.order.1
    exact c.order.1.trans (ih m)

/-- The record is in a certified streak, not just a descriptor whose source
vertex happens to lie on the same edge as the crossing. -/
def EndsAt (τ : Params) (S T : Finset Point) (H : Finset Shortcut) (z : SiteData) (a : ℝ) :=
  ∃ (seg : HeldSegment T H (storedRows (UpperChain S) rfl))
    (row : Record (storedRows (UpperChain S) rfl) T H),
    row ∈ stored seg.cells ∧ History.Corresponds τ row z ∧
      ∃ e : EdgeEquality S T H, row.hi = .equality e ∧ e.point.1 = a

theorem EndsAt.earlier {z : SiteData} {a : ℝ} (hit : EndsAt τ S T H z a)
    (cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T)) :
    ∃ u ∈ upperHull S, u ∈ upperHull T ∧ u.1 < a ∧
      ∃ v ∈ upperHull S, v ∈ upperHull T ∧ v.1 = a := by
  obtain ⟨seg,row,m,_,e,hi,rfl⟩ := hit
  have lt := after_start seg.cells m
  rw [hi] at lt
  exact ⟨_,seg.a.front,(front_unchanged cuts seg.a.inner).mp seg.a.facing,lt,
    _,e.front,(front_unchanged cuts e.inner).mp e.facing,rfl⟩

def EndsBy (τ : Params) (J : Inputs) (x : Data) (d : Bool) (a : ℝ) :=
  ∃ z ∈ History.plain x d, ∃ c ≤ a, EndsAt τ (J.side d).toFinset
    (J.side (!d)).toFinset (x.family τ (!d)) z c

theorem no_end {l r a b : Point} (first : FirstBridge J l r)
    (ok : J.Legal) (gp : GeneralPosition J.points) (dis : Disjoint J.left.toFinset J.right.toFinset)
    (n : Nested J.left.toFinset J.right.toFinset a b) (cert : Certificate τ J x) (d : Bool) :
    ¬ EndsBy τ J x d r.1 := by
  obtain ⟨e,uniq⟩ := first.unique ok gp dis n
  rintro ⟨z,_,c,le,hit⟩
  obtain ⟨u,s,t,lt,v,h,k,eq⟩ := hit.earlier (by
    intro i m
    have cut := ((cert.directions (!d)).active i m).2
    rwa [Bool.not_not] at cut)
  have same : u = v := by
    cases d
    · exact (uniq u s t (lt.le.trans le)).trans (uniq v h k (eq.le.trans le)).symm
    exact (uniq u t s (lt.le.trans le)).trans (uniq v k h (eq.le.trans le)).symm
  exact lt.ne ((congrArg Prod.fst same).trans eq)

/-- An actual owner in the archived heap has no preceding ordinary
record ending at its crossing, even if either archive is searched. -/
def BoundaryOwner (τ : Params) (J : Inputs) (x : Data) :=
  ∃ d, ∃ s ∈ x.archive d, ∃ o ∈ s.owner, atCrossing τ J d s o ∧
    FirstBridge J (o.left.eval τ) (o.right.eval τ) ∧
    ∀ b, ¬ EndsBy τ J x b (o.right.eval τ).1

theorem boundary_owner {I : Inputs} {u : Name} (logic : Logical x I ∅ u) :
    ∀ᶠ τ in levels, BoundaryOwner τ (painted τ I ∅) x := by
  filter_upwards [first_bridge logic.legal,seed_nested logic.legal,
    TieBookWrapper.padded logic.legal ∅,logic.cert] with τ first nested pad cert
  obtain ⟨l,r,br⟩ := first
  obtain ⟨a,b,n⟩ := nested
  obtain ⟨o,m,eq⟩ := List.mem_map.mp (cert.bridges.mem_iff.mpr br.mixed)
  obtain ⟨s,ms,mo⟩ := List.mem_filterMap.mp m
  obtain ⟨d,md⟩ : ∃ d, s ∈ x.archive d :=
    (List.mem_append.mp ms).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact ⟨d,s,md,o,mo,(cert.directions d).crossings _ md _ mo,br,
    no_end br pad.legal pad.general pad.apart n cert⟩

end DCH.Unified.Merger.SpineCore
