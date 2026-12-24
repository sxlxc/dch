module
public import DCH.Unified.Merger.SpineCore.PivotShoulder
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Seek
open Overlay Historical Set GuardIndex Init
variable {S V T : Finset Point} {H L : Finset Shortcut} {τ : Params}
  {ss us : List SiteData} {v : SpliceView} {l r : Point} {own : SpliceView.AnchorOwners v}
  {a e p q : SiteEnd S V H} {table : CandidateTable S} {d : Bool} {y mid : ℝ}
  {A I : Inputs} {x : Data} {b : Bool} {c : Columns} {z : SiteData}
open Cross (Stu Model)
variable {w : History.Guarded τ S V T H L ss us v l r own} {query : Point} {bound : ℝ}
variable {k : Shortcut} {u : Point} {P : History.Pair τ S V H L ss us}

variable {h base : Heap} {root : ℕ} {pivot : Loc} {f : Word}
open DisjointCoreFront (lane_side)

theorem anchor (m : Model τ A I x c) (graph : Graph x root base) (geo : Geometry τ A x h c)
    (P : PairAt τ A x b) (mp : pivot ∈ x.lane b)
    (pos : (pivot.eval τ).1 ∈ Ico P.e.point.1 P.f.point.1)
    (zone : (pivot.eval τ).1 ∈ forwardZone (Stu A (!b)) (Stu A b) (x.family τ b))
    (contacts : Extract.Contacts x h pivot f) : Center x τ A b c (pivot.eval τ) f := by
  have dir := m.cert.directions b
  have launch (a : Loc) (ma : a ∈ x.lane b) (pin : Extract.Pin h a f)
      (eligible : PinnedVertex τ A x b a)
      (y : (a.eval τ).1 ∈ Icc P.e.point.1 P.f.point.1)
      (fw : (a.eval τ).1 ∈ forwardZone (Stu A (!b)) (Stu A b) (x.family τ b))
      (le : (a.eval τ).1 ≤ (pivot.eval τ).1)
      (few : ∃ pool : Finset ℝ, pool.card ≤ 5 ∧ ∀ z ∈ spine x,
        c.hi z ∈ Ioc (a.eval τ).1 (pivot.eval τ).1 → c.hi z ∈ pool) :
      Center x τ A b c (pivot.eval τ) f := by
    obtain ⟨_,land,z,mz,eq,lt,row,lk,ptr⟩ := geo.pins b P a ma eligible y fw
    obtain ⟨_,rd,hit⟩ := pin
    obtain rfl := Option.some.inj (rd.symm.trans lk)
    rw [←hit,ptr]
    exact locate_center m P pos mz ⟨eq.le.trans land.le,lt⟩ le few
  rcases contacts with ⟨free,pin⟩|⟨cut,mc,owner,a,z,u,br,pair,mark,pin⟩
  · exact launch pivot mp pin (.inl (clear_vertex dir m.pad.legal mp free)) (Ico_subset_Icc_self pos) zone le_rfl
      ⟨∅,by simp,by simp⟩
  rw [lane_side graph mp] at mc br pair
  obtain ⟨k,ev,above⟩ := (dir.owners _ mp _ mc).mp owner
  have mk : k ∈ x.family τ b := List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,mc,ev⟩)
  obtain ⟨j,ej,nextAbove⟩ := (dir.owners _ pair.mem.2 _ mc).mp mark
  obtain rfl := Option.some.inj (ev.symm.trans ej)
  have run := Ends.owner_iff dir m.pad.legal mc br
  have mid := (run _ mp).mp owner
  have adj := pair.eval (dir.source.trans (m.pad.legal.side_canonical b))
  have below {v : Loc} (mv : v ∈ x.lane b) (ne : v.shortcut ≠ some cut.addr) :
      (v.eval τ).2 ≤ k.height (v.eval τ).1 :=
    le_of_not_gt fun lt => ne ((dir.owners _ mv _ mc).mpr ⟨k,ev,lt⟩)
  have tip := vertex_of_lane dir m.pad.legal mp
  have hid : Hidden (Stu A b) (x.family τ b) k (a.eval τ) (u.eval τ) (pivot.eval τ) (z.eval τ) :=
    ⟨mk,dir.apart,adj,tip,vertex_of_lane dir m.pad.legal br.right,
      below br.left br.neLeft,below br.right br.neRight,nextAbove,above,
      adj.2.2.2 _ tip mid.1,mid.2⟩
  obtain ⟨F⟩ := hid.faces
  have early : P.e.point.1 ≤ (u.eval τ).1 := by
    by_contra! later
    exact (hid.lower F P ⟨F.high.trans later,pos.1⟩ (P.range P.e)).ne
      (Seeding.common P.strip P.e (P.range P.e))
  have range : (u.eval τ).1 ∈ Icc P.e.point.1 P.f.point.1 :=
    ⟨early,hid.before.trans pos.2.le⟩
  have fw := forward_of_le P range (hid.lower F P ⟨F.high,hid.before⟩ range).le
  obtain ⟨pool,cap,cover⟩ := hid.pool F m P F.high.le (fun t mt =>
    hid.lower F P ⟨F.high.trans mt.1,mt.2⟩ ⟨early.trans mt.1.le,mt.2.trans pos.2.le⟩)
  exact launch u pair.mem.2 pin (.inr ⟨cut,mc,a,pair,br.neLeft,mark⟩) range fw hid.before
    ⟨pool,cap,cover⟩

theorem exposed (w : History.Guarded τ S V T H L ss us v l r own)
    (visible : v.old ∈ upperVertices (S ∪ V : Finset Point)) :
    v.old.1 ∈ Ico w.pair.e.point.1 w.pair.f.point.1 ∧ v.old.1 ∈ forwardZone S V H := by
  have low := (w.facts.valid.old_left_link w.facts.west).2.2.1
  have high := (w.facts.valid.old_right_link w.facts.east).2.2.1
  have pos := w.faces.low.1.trans low.le
  have lt := high.trans_le w.faces.high.2
  have off := Finset.disjoint_left.mp w.pair.strip.dis.symm
    (upperVertices_subset _ w.facts.valid.old_vertex)
  exact ⟨⟨pos,lt⟩,(exposed_above w.facts.valid w.facts.west w.facts.east visible off
    (Rim.span (w.pair.strip.domains _ ⟨pos,lt.le⟩).1) w.pair.strip.front).2.le⟩

end Seek

end DCH.Unified.Merger.SpineCore
