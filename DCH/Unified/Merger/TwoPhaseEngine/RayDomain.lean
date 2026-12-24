module
public import DCH.Unified.Merger.TwoPhaseEngine.WingPath
public import DCH.Unified.Merger.TwoPhaseEngine.Shoot
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical


open ColumnRay SymbolicApply Set SpineCore DisjointCoreCreate.Bridge
namespace Wing
variable {x : Data} {d east : Bool} {J : Inputs} {τ : Params} {r : ℕ}
  {base g h : Heap} {tab : IncidentTable} {a b : Point} {p q : Loc} {c : Cut}
local notation "U" => List.toFinset (Inputs.side J d)
local notation "F" => Data.family x τ d

variable {S T : Finset Point} {H : Finset Shortcut} {cert : PointCertificate S T H}
  {left right : ColumnRay.Shot} {v : ColumnRay.Window}

theorem site_consecutive (site : ColumnRay.Site x d τ g h cert left right v) :
    Consecutive (x.lane d) v.l v.r := by
  obtain ⟨pre,post,eq,_⟩ := site.slice
  exact ⟨pre ++ v.before,v.after_ ++ post,by
    simpa [ColumnRay.Window.all,ColumnRay.Window.left,ColumnRay.Window.right] using eq⟩

/-- Even a window with additional prefix and suffix columns cannot use
the tips of an effective shortcut as the raw split edge. -/
theorem shortcut_not_split (_graph : Graph x r base) (dir : Direction τ J x d)
    (legal : J.Legal) (mc : c ∈ x.cuts d) (l : v.l.eval τ = c.left.eval τ)
    (rr : v.r.eval τ = c.right.eval τ) :
    ¬ ColumnRay.Site x d τ g h cert left right v := by
  intro site
  have edge := (site_consecutive site).eval (dir.source.trans (legal.side_canonical d))
  obtain ⟨k,ev,mk⟩ := cut_eval dir mc
  have tips : k.left = v.l.eval τ ∧ k.right = v.r.eval τ := by
    unfold SymbolicCreate.SymShortcut.evalOption at ev
    split at ev
    · cases Option.some.inj ev
      exact ⟨l.symm,rr.symm⟩
    contradiction
  have vl := tips.1.symm ▸ edge.1
  have vr := tips.2.symm ▸ edge.2.1
  obtain ⟨u,m,above⟩ := (dir.active k mk).1
  have mid := (strict_iff_inside vl vr m).mp above
  rw [tips.1,tips.2] at mid
  exact mid.2.not_ge (edge.2.2.2 _ m mid.1)

theorem shot_lane (site : ColumnRay.Site x d τ g h cert left right v) :
    left.site.polarity = !d ∧ right.site.polarity = !d := by
  constructor
  · rw [site.left.opposite,Bool.not_not]
  rw [site.right.opposite,Bool.not_not]

end Wing

end DCH.Unified.Merger.TwoPhaseEngine
