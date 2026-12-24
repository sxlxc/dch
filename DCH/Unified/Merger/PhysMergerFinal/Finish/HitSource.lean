module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.PhysMergerFinal.Finish.HitDestinations
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FourArchive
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
open HitBalance (Slot slots edge)
variable {M : Layout} {x : Data} {d : Bool} {ss : List SiteData}
  {h : Heap} {l t : Segment} {keep : Bool → List SiteData}
  {τ : Params} {J : Inputs}

theorem Source.of_targets (ok : UniqueAddress M x)
    (archive : ∀ d, x.archive d = (if d then t.fresh else l.fresh) ++ keep d)
    (active : ∀ d s, s ∈ slots x d → M.mutable (address M s))
    (previous : ∀ d s, s ∈ slots x d →
      (busy M h (address M s)).Perm ((hitList (keep (!d)) (edge x d s)).map Word.ptr))
    (targets : ∀ d, Targets x d (if d then l.fresh else t.fresh)) :
    Source M x h l t keep := by
  refine ⟨archive,active,previous,fun d _ m => (targets d).direct ok m,?_⟩
  intro d s m
  have a := (targets (!d)).other ok m
  cases d <;> exact a

def Sources (x : Data) (ss : List SiteData) := ∀ z ∈ ss, ∀ hi,
  (z.endAt hi).kind = .established → ∀ l ∈ (z.endAt hi).line, x.hitSource l

theorem targets_of_certificate (c : BareCertificate τ J x)
    (pair : History.Paired τ J x d)
    (present : ∀ z ∈ x.archive (!d), z.owner = none → z ∈ History.plain x (!d))
    (sub : ss ⊆ x.archive (!d)) (sources : Sources x ss) (cover : Covered x d ss) :
    Targets x d ss := by
  obtain ⟨P⟩ := pair
  refine Targets.of_covered cover ?_
  intro z m hi k u n
  refine ⟨sources _ m hi k _ n,?_⟩
  obtain ⟨_,_,_,_,v,mv,_,_,w,mw,_⟩ := FourHits.selected c P present _ (sub m) hi k
  cases Option.some.inj (n.symm.trans mv)
  exact Option.isSome_iff_exists.mpr ⟨_,mw⟩

end Indexing

end DCH.Unified.Merger.PhysMergerFinal.Finish
