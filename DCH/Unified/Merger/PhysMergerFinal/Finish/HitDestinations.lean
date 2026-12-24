module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.DistinctHits
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexFull
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Indexing
open HitBalance (Slot)
variable {M : Layout} {x : Data} {d b : Bool} {s t : HitBalance.Slot}
  {v w : Loc} {l : Line} {c k : Cut} {ss : List SiteData}


theorem UniqueAddress.route (ok : UniqueAddress M x) (src : x.hitSource l) (ha : v ∈ l.hitA)
    (ms : s ∈ HitBalance.slots x d) (p : HitBalance.edge x d s v w) :
    l.route.getD (M.index v) = address M s := by
  rcases s with u|c
  · obtain ⟨rfl,_⟩ := p
    have mv : v ∈ x.lane d := by simpa [HitBalance.slots] using ms
    rcases src with ⟨empty,_⟩|⟨c,mc,_,h⟩
    · rw [empty];rfl
    have no := ok.copies (in_all mv) mc
    rcases h v ha with rfl|rfl <;> simp [Cut.ids] at no
  obtain ⟨rfl,rfl⟩ := p
  have mc : c ∈ x.cuts d := by simpa [HitBalance.slots] using ms
  rcases src with ⟨_,h⟩|⟨k,mk,eq,h⟩
  · exact (ok.copies (h _ ha) (Cut.both mc) (by simp [Cut.ids])).elim
  have shared : c.left.cache ∈ k.ids := by
    rcases h _ ha with e|e <;> simp [e,Cut.ids]
  obtain rfl := ok.identify (Cut.both mc) mk (by simp [Cut.ids]) shared
  rw [eq];rfl

def Targets (x : Data) (d : Bool) (ss : List SiteData) :=
  ∀ z ∈ ss, ∀ hi, (z.endAt hi).kind = .established → ∀ l ∈ (z.endAt hi).line,
    ∀ w ∈ l.hitB, x.hitSource l ∧ ∃ v ∈ l.hitA,
      ∃ s ∈ HitBalance.slots x d, HitBalance.edge x d s v w

theorem Targets.direct (a : Targets x d ss) (ok : UniqueAddress M x)
    (m : s ∈ HitBalance.slots x d) :
    Direction M (address M s) (HitBalance.edge x d s) ss := by
  intro z n hi est l ml w mw
  obtain ⟨src,v,mv,t,mt,hit⟩ := a z n hi est l ml w mw
  refine ⟨_,mv,fun eq => ?_,ok.route src mv m⟩
  obtain rfl := (ok.distinct mt m ((ok.route src mv mt hit).symm.trans eq)).2
  exact hit

theorem Targets.other (a : Targets x (!d) ss) (ok : UniqueAddress M x)
    (m : s ∈ HitBalance.slots x d) :
    Direction M (address M s) (fun _ _ => False) ss := by
  intro z n hi est l ml w mw
  obtain ⟨src,v,mv,t,mt,hit⟩ := a z n hi est l ml w mw
  refine ⟨_,mv,fun eq => ?_,False.elim⟩
  have clash := (ok.distinct mt m ((ok.route src mv mt hit).symm.trans eq)).1
  cases d <;> contradiction

theorem Targets.cover (a : Targets x d ss) : Covered x d ss := by
  intro z n b mb hit
  obtain ⟨est,l,ml,_,_,w,mw,_⟩ := hit
  obtain ⟨hi,rfl⟩ : ∃ hi, b = z.endAt hi := by
    rcases List.mem_cons.mp mb with eq|m
    · exact ⟨false,eq⟩
    exact ⟨true,List.mem_singleton.mp m⟩
  obtain ⟨_,v,mv,s,ms,e⟩ := a z n hi est l ml w mw
  exact ⟨s,ms,est,l,ml,v,mv,w,mw,e⟩

theorem Targets.of_covered (cover : Covered x d ss)
    (read : ∀ z ∈ ss, ∀ hi, (z.endAt hi).kind = .established → ∀ l ∈ (z.endAt hi).line,
      x.hitSource l ∧ l.hitA.isSome) : Targets x d ss := by
  intro z n hi k l ml w mw
  obtain ⟨src,has⟩ := read _ n hi k _ ml
  obtain ⟨v,mv⟩ := Option.isSome_iff_exists.mp has
  have mem : z.endAt hi ∈ [z.lo,z.hi] := by cases hi <;> simp [SiteData.endAt]
  obtain ⟨s,ms,_,f,mf,a,ma,u,mu,h⟩ := cover z n _ mem ⟨k,l,ml,v,mv,w,mw,trivial⟩
  obtain rfl := Option.some.inj (ml.symm.trans mf)
  obtain rfl := Option.some.inj (mw.symm.trans mu)
  exact ⟨src,_,ma,_,ms,h⟩

end Indexing

end DCH.Unified.Merger.PhysMergerFinal.Finish
