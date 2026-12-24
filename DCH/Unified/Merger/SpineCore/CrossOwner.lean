module
public import DCH.Unified.Merger.SpineCore.CrossBand
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Cross
open Overlay Historical Seeding Axis DisjointCoreFront
open Set
variable {S T : Finset Point} {G K : Finset Shortcut} {τ : Params} {A I : Inputs}
  {x : Data} {g base h f : Heap} {r : ℕ} {tab : IncidentTable}
  {d : Bool} {c : Columns} {z : SiteData} {o : OwnerRec}

structure Describes (τ : Params) (o : OwnerRec) (d : Bool) (w : Joint A d) : Prop where
  side : o.left.side = d
  left : o.leftSrc.eval τ = w.e.l
  right : o.rightSrc.eval τ = w.i.r
  between : w.e.point.1 ∈ Ioo (o.left.eval τ).1 (o.right.eval τ).1

theorem Model.describe (m : Model τ A I x c) (mo : o ∈ owners x) :
    ∃ w : Joint A o.left.side, Describes τ o o.left.side w := by
  obtain ⟨s,ms,own⟩ := List.mem_filterMap.mp mo
  obtain ⟨b,mem⟩ : ∃ b, s ∈ x.archive b :=
    (List.mem_append.mp ms).elim (fun n => ⟨false,n⟩) (fun n => ⟨true,n⟩)
  obtain ⟨_,side,l,r,e,i,eq,a,b',lt,gt⟩ := (m.cert.directions b).crossings _ mem o own
  subst b
  have left : o.leftSrc.eval τ = e.l := l ▸ a.2.1
  have right : o.rightSrc.eval τ = i.r := r ▸ b'.2.1
  obtain ⟨d,ev⟩ := m.cert.sources s ms o own
  rw [d] at ev
  obtain ⟨p,q,n⟩ := m.nest
  have proper : DisjointCoreCreate.Bridge.Proper (Stu A o.left.side) (Stu A (!o.left.side))
      (o.left.eval τ) (o.right.eval τ) (o.leftSrc.eval τ) (o.rightSrc.eval τ) := by
    cases h : o.left.side <;> rw [h] at ev
    · exact DisjointCoreCreate.Bridge.west n ev
    exact DisjointCoreCreate.Bridge.east n ev
  obtain ⟨u,v,_,au,vb,_,_,_,_,slope,_⟩ := proper
  have ue := (same_edge au e.edge (.inl left)).2
  have vi := (same_edge vb i.edge (.inr right)).1
  rw [left,right,ue,vi] at slope
  exact ⟨⟨e,i,eq.symm,slope⟩,rfl,left,right,lt,gt⟩

theorem Turn.common (w : Turn S T) :
    roof (UpperChain S) w.e.point.1 = roof (UpperChain T) w.e.point.1 := by
  have eq := w.i.height
  rw [w.same] at eq
  exact w.e.height.symm.trans eq

theorem bounds (p : StripAt τ A x false) (w : Joint A d) :
    w.e.point.1 ∈ Icc p.e.point.1 p.f.point.1 := by
  cases d
  · exact p.range (Seeding.install w.e p.strip.front)
  exact p.reverseRange (Seeding.install w.e p.strip.back)

theorem Model.tiles (m : Model τ A I x c) (p : StripAt τ A x false) :
    Tiles c p.e.point.1 p.f.point.1 (spine x) := by
  obtain ⟨a,b,nest⟩ := m.nest
  obtain ⟨ps,eq,rows⟩ := History.realize (m.cert.directions false).archive
    (m.pad.legal.side_canonical true)
  obtain ⟨qs,eq',rows'⟩ := History.realize (m.cert.directions true).archive
    (m.pad.legal.side_canonical false)
  have w := p.strip
  have rev := p.reverseRange
  rw [←w.lo,←w.hi] at rev
  have pol (d) (v) (h : v ∈ History.plain x d) :=
    (m.cert.directions d).polarity _ (Data.mem_serial.mp (List.mem_filter.mp h).1)
  have path := alternate w.toGeometry w.lo w.hi (Axis.first nest w p.range) w.width.le
    (History.ranges w.toGeometry p.range eq) (History.ranges w.flip.toGeometry rev eq')
    (onLane rows (pol false) (m.shape.bounds true)) (onLane rows' (pol true) (m.shape.bounds false))
  exact (path.exact_ (n:=x.both.length) (by
    rw [Data.both,List.length_append,←(x.serial_perm false).length_eq,←(x.serial_perm true).length_eq]
    exact Nat.add_le_add (List.length_filter_le ..) (List.length_filter_le ..))).1

end Cross

end DCH.Unified.Merger.SpineCore.Init
