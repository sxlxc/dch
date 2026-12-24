module
public import DCH.Unified.Merger.DisjointCoreCreate.CutHeight
public import DCH.Unified.Merger.DisjointCoreCreate.Spacing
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
open TieBookWrapper (Name volume)
namespace Archive

def ownerPairs (x : Data) := (x.both.filterMap SiteData.owner).map (fun o => (o.left,o.right))

structure Indexed (x : Data) (I : Inputs) : Prop where
  initial : x.presentation = none
  cuts : ∀ b, (x.cuts b).map Cut.symbolic = cutPlan I b
  marks : ∀ b, Cuts.Marked x b
  polarity : ∀ b, ∀ s ∈ x.archive b, s.polarity = b
  partners : ∀ s ∈ x.both, ∀ o ∈ s.owner, Bridge.OwnerAt x s o
  edges : (ownerPairs x).Perm (mixed x.hull)
  linked : x.Unanchored
  index : x.SiteIndex
  jumps : ∀ b i d, x.jump b i d = none
  rows : ∀ᶠ p in levels, ∀ b, Written p (painted p I ∅) I b x

variable {x : Data} {I : Inputs} {h : Heap} {u : Name}

theorem Indexed.cert (a : Indexed x I) (legal : I.Legal) (body : Assembled x h)
    (projection : ∀ᶠ p in levels, Bridge.Projection x I (painted p I ∅) p)
    (sym : x.hull.map Loc.point = hull I) :
    ∀ᶠ p in levels, Certificate p (painted p I ∅) x := by
  filter_upwards [projection,seed_geometry I legal,initialCutFacts legal a.cuts,a.rows,
    seed_archive legal false (a.cuts _),seed_archive legal true (a.cuts _),
    seed_spaced legal false (a.cuts _),seed_spaced legal true (a.cuts _)] with
    p pr geom facts rows l r sl sr
  let J := painted p I ∅
  refine ⟨?_,?_,?_,.inr a.linked,fun s m o e => ((a.partners _ m _ e).correct pr).1⟩
  · intro b
    have f := facts b
    obtain ⟨owners,pool,strict,guards⟩ := Cuts.initial_fields pr body (a.marks b) f
    refine ⟨pr.lane b,f.valid,f.active,f.apart,owners,pool,strict,?_,a.polarity b,?_,?_,?_⟩
    · intro c mc
      obtain ⟨l,r,ml,mr,cl,cr,el,er,nonempty,run⟩ := guards c mc
      exact ⟨l,r,ml,mr,by simp [cl],by simp [cr],fun _ => el,fun _ => er,nonempty,run⟩
    · intro s m o e
      have mem : s ∈ x.both := by
        cases b
        · exact List.mem_append_left _ m
        exact List.mem_append_right _ m
      have ev := ((a.partners s mem o e).correct pr).2
      rw [a.polarity b s m] at ev
      exact ev
    · rw [Data.serial_initial a.initial]
      cases b
      · exact l (rows false)
      exact r (rows true)
    cases b
    · exact sl (rows false)
    exact sr (rows true)
  · rw [← geom.2.2.1,← sym,List.map_map];rfl
  rw [← pr.edges]
  have perm := a.edges.map (evalEdge p)
  rw [ownerPairs,List.map_map] at perm
  exact perm

def OriginalHits (x : Data) : Prop :=
  ∀ d, ∀ s ∈ x.archive d, ∀ b ∈ [s.lo,s.hi], b.kind = .established →
    ∀ l ∈ b.line, ∀ v ∈ l.hitA, ∀ w ∈ l.hitB, Bridge.Consecutive (x.lane (!d)) v w

theorem Indexed.logical (a : Indexed x I) (legal : I.Legal) (body : Assembled x h)
    (projection : ∀ᶠ p in levels, Bridge.Projection x I (painted p I ∅) p)
    (sym : x.hull.map Loc.point = hull I) (src : ∀ b, (x.lane b).map Loc.point = source I ∅ b)
    (names : ∀ p ∈ I.visible, ∃ v ∈ x.lane (Tie.leader I ∅ p),
      v.point = real ∅ (Tie.leader I ∅ p) p ∧ v.addr = u p)
    (order : PublicOrder x.hull I u) (space : slots x.both ≤ 256*volume I)
    (hits : OriginalHits x) :
    Logical x I ∅ u :=
  ⟨legal,src,names,order,cut_count legal src a.cuts,space,
    x.bypasses_empty a.jumps,a.index,
    fun d s m b e k l o v h w n => .inl ⟨rfl,hits d s m b e k l o v h w n⟩,
    a.cert legal body projection sym⟩

end Archive
end DCH.Unified.Merger.DisjointCoreCreate
