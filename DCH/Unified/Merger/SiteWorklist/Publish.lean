module

public import DCH.Unified.Merger.SiteWorklist.Forward
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

open DCH.Merger DCH.Merger.Overlay Set
namespace Atlas
variable {S T U V : Finset Point} {H K : Finset Shortcut}
  {d : Atlas S T H} {e : Atlas T S K} {xs ys b : List Site} {l r : ℝ}

theorem Layout.dynamic {h k : Rows 10}
    (plan : Layout d e U V l r xs ys)
    (one : d.Environment U h) (two : e.Environment V k)
    (forward : ∀ x ∈ xs, d.Fits x → Clear d x)
    (rays : e.RayAgreement k) (reverse : Simple e k ys.reverse b) :
    (∃ ps, Published d e xs b ps ∧ CertifiedPiece.Tiles l r ps) ∧
    (l < r → ∀ z : Point, z.1 ∈ Icc l r → z ∈ upperHull S → z ∈ upperHull T →
      z ∈ d.events xs ++ e.events b) := by
  induction plan generalizing b with
  | nil =>
    cases reverse
    exact ⟨⟨[],.nil,rfl⟩,fun h => (lt_irrefl _ h).elim⟩
  | @front x xs ys r piece _ ih =>
    have gap := forward x List.mem_cons_self piece.1
    have tile : SiteBand.Tiling U (d.left x).point.1 (d.right x).point.1 ([x].map d.band) :=
      .cons (d.band x) ⟨gap,fun _ hx => piece.2.1.normal_polarity gap.some hx⟩ piece.1.order.1 (.nil _)
    have exact_ (z : Point) (col : z.1 ∈ Icc (d.left x).point.1 (d.right x).point.1)
        (p : z ∈ upperHull S) (q : z ∈ upperHull T) : z ∈ d.events [x] :=
      List.mem_map.mpr ((tile.exact_equalities piece.2.1 piece.1.order.1
        one.cuts one.gp one.dis piece.2.2 col).mpr ⟨p,q⟩)
    obtain ⟨ps,cov,pub⟩ := toPieces (K:=K) tile
    obtain ⟨⟨qs,done,cover⟩,next⟩ := ih (fun y m => forward y (.tail _ m)) reverse
    refine ⟨⟨_,.front (u:=[x]) pub done,cov.append cover⟩,?_⟩
    intro _ z col p q
    rw [show x::xs = [x]++xs from rfl,events_append,List.append_assoc,List.mem_append]
    by_cases test : z.1 ≤ (d.right x).point.1
    · exact .inl (exact_ z ⟨col.1,test⟩ p q)
    exact .inr (next ((not_le.mp test).trans_le col.2) z ⟨(not_le.mp test).le,col.2⟩ p q)
  | @back y xs ys r piece _ ih =>
    obtain ⟨b,u,rfl,rest,run⟩ := reverse.partition ys.reverse [y] (List.reverse_cons ..)
    obtain ⟨tile,exact_⟩ := simple_block two rays piece run
    obtain ⟨ps,cov,pub⟩ := toReverse (K:=H) tile
    obtain ⟨⟨qs,done,cover⟩,next⟩ := ih forward rest
    refine ⟨⟨_,.back pub done,cov.append cover⟩,?_⟩
    intro _ z col p q
    rw [events_append,←List.append_assoc,List.mem_append]
    by_cases test : z.1 ≤ (e.right y).point.1
    · exact .inr (exact_ z ⟨col.1,test⟩ q p)
    exact .inl (next ((not_le.mp test).trans_le col.2) z ⟨(not_le.mp test).le,col.2⟩ p q)


variable {h k : Rows 10}
theorem Layout.publish (plan : Layout d e U V l r xs ys)
    (width : l < r) (one : d.Environment U h) (two : e.Environment V k)
    (forward : ∀ x ∈ xs, d.Fits x → Clear d x)
    (rays : e.RayAgreement k) (reverse : Simple e k ys.reverse b) :
    ∃ ps, Certificate d e l r xs b ps := by
  obtain ⟨⟨ps,pub,tile⟩,complete⟩ := plan.dynamic one two forward rays reverse
  obtain ⟨sorted,range,_⟩ := ordered tile
  refine ⟨ps,pub,tile,sorted.sublist (List.dedup_sublist _),List.nodup_dedup _,?_⟩
  intro z
  constructor
  · intro mem
    refine ⟨range z (List.mem_dedup.mp mem),?_⟩
    rcases List.mem_append.mp ((pub.exact z).mp mem) with hit|hit
    · exact event_sound one.cuts hit
    exact (event_sound two.cuts hit).symm
  rintro ⟨col,u,v⟩
  exact (pub.exact z).mpr (complete width z col u v)

end Atlas

end DCH.Unified.Merger.SiteWorklist
