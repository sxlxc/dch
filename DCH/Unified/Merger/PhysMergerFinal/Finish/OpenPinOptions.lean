module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPinSafe
import Mathlib.Tactic

/-! Preserving shortcut identities keeps every exterior pin eligible on the same site. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open SpineCore.Init TwoPhaseEngine Overlay Historical PhysMergerStep Set
namespace PinCourse.Wing
variable {d : Bool} {z : SiteData} {τ : Params}

open DisjointCoreCreate
open Excursion (tags)
variable {x : Data} {base : Heap} {ls rs : Tip.Register} {i : ℕ}
  {l r : List Loc} {A B : Inputs} {c k : Columns} {pre post west east : List SiteData}
  {w : SpineBack.Window}
local notation "relabel" => Relabel.loc (Excursion.tags ls rs)
local notation "reuse" => Incident.site (Excursion.tags ls rs)

variable {v e : Loc} {a vs : List Loc}

def Inherited (job : Work root I J K G u b flip p xs h f src out) (w : SpineBack.Window)
    (gone : List SiteData) (τ : Params) (c : Columns) (d : Bool) (v : Loc) (z : SiteData) :=
  let A := painted τ I K
  (v ∈ w.clipped d ∧ z ∈ w.band.mid) ∨ (v ∉ w.clipped d ∧
    ∃ q ∈ job.x.lane d, q ≠ job.a.pivot ∧ q.cache = v.cache ∧ q.eval τ = v.eval τ ∧
      PinnedVertex τ A job.x d q ∧
      (q.eval τ).1 ∈ forwardZone (A.side (!d)).toFinset (A.side d).toFinset (job.x.family τ d) ∧
      (∃ Q : PairAt τ A job.x d, (q.eval τ).1 ∈ Icc Q.e.point.1 Q.f.point.1) ∧
      ∀ y ∈ spine job.x, (q.eval τ).1 ∈ Ico (c.lo y) (c.hi y) →
        y.addr = z.addr ∧ y ∉ job.rows.map Prod.snd ∧ y ∉ gone)

def Options (job : Work root I J K G u b flip p xs h f src out) (x : Data)
    (w : SpineBack.Window) (gone : List SiteData) (τ : Params) (c : Columns) :=
  let B := painted τ J G
  ∀ d, ∀ P : PairAt τ B x d, ∀ v ∈ x.lane d, PinnedVertex τ B x d v →
    (v.eval τ).1 ∈ Icc P.e.point.1 P.f.point.1 →
    (v.eval τ).1 ∈ forwardZone (B.side (!d)).toFinset (B.side d).toFinset (x.family τ d) →
    ∀ z ∈ spine x, Selective.Located τ (Axis.columns τ B x) v z →
      Inherited job w gone τ c d v z

namespace Passage
variable (path : Passage job x w ls rs pre post west east l r τ c)
include path

theorem options (graph : Graph x i base)
    (keep : ∀ v, (relabel v).shortcut = v.shortcut) : Options job x w (west ++ east) τ c := by
  intro d P v mv eligible ran zone z mz pos
  have en := enabled_of_pin graph (path.next.cert.directions d) mv eligible
  have pol := outer path.next P mv mz pos ran zone
  by_cases mid : z ∈ w.sites.mid
  · have vis : v ∈ course x d := List.mem_filter.mpr ⟨mv,decide_eq_true en⟩
    exact .inl ⟨(path.exact d v).mpr ⟨vis,z,mid,pos⟩,by simp [SpineBack.Window.band,mid]⟩
  have off : v ∉ w.clipped d := by
    intro m
    obtain ⟨_,u,mu,where_⟩ := (path.exact d v).mp m
    have mem : u ∈ spine x := by simp [path.interval.order,Slice.full,mu]
    exact mid ((Selective.same_column path.next.shape.order mz mem pos where_) ▸ mu)
  have reused : z ∈ (pre ++ post).map reuse := by
    rw [List.map_append,←path.ret.left,←path.ret.right]
    simp [path.interval.order,Slice.full,mid] at mz
    exact List.mem_append.mpr mz
  obtain ⟨y,my,rfl⟩ := List.mem_map.mp reused
  have origin : v ∈ (job.data.lane d).map relabel := path.ret.lanes d ▸ mv
  obtain ⟨q,mq,rfl⟩ := List.mem_map.mp origin
  obtain ⟨lo,hi⟩ := path.preserved y my
  have oldpos : Selective.Located τ c q y := by
    rw [Selective.Located,lo,hi] at pos
    exact pos
  have oldpol : y.polarity = !d := pol
  obtain ⟨Q⟩ := pair path.prev d
  have ext : ExteriorPoint job τ d q := by
    intro eq
    have inside := strict_inside path.next P mv mz pol pos
    rw [lo,hi] at inside
    exact (path.marg y my (eq ▸ oldpol) _ inside).imp And.right And.right
  obtain ⟨mq',_,ne,_,back⟩ := path.st.access graph path.ret.lanes
    (Selective.increasing path.prev b) (Selective.increasing path.next b) (.inr mq) ext
  obtain ⟨_,_,_,live,_⟩ := (before job).physical
  have was := path.ret.was my
  have old := (back en).resolve_right fun e => e.2.2 (keep _)
  obtain ⟨inside,before_⟩ := in_zone path.prev Q was oldpol oldpos
  refine .inr ⟨off,q,mq',ne,rfl,rfl,was_eligible path.prev live.graph mq' old,
    before_,⟨Q,inside⟩,?_⟩
  intro u mu loc
  obtain rfl := Selective.same_column path.prev.shape.order was mu oldpos loc
  exact ⟨rfl,path.ret.survives path.prev.shape.order my⟩

end Passage

def Covered (job : Work root I J K G u b flip p xs h f src out)
    (x : Data) (w : SpineBack.Window) (gone : List SiteData) :=
  ∀ᶠ t in levels, ∀ cols, Geometry t (painted t I K) job.x h cols →
    SafeColumns job x w t cols gone ∧ Options job x w gone t cols

theorem covered {name : Name} (marg : ∀ᶠ t in levels, ∀ cols, Geometry t (painted t I K) job.x h cols → Exterior job t cols pre post)
    (keep : ∀ v, (relabel v).shortcut = v.shortcut)
    (graph : Graph x i base) (logic : BareLogical x J G name)
    (ret : Retained job x w ls rs pre post west east)
    (interval : Interval x w) (active : Exact x w J G)
    (preserved : ∀ᶠ t in levels, ∀ z ∈ pre ++ post,
      (Axis.columns t (painted t J G) x).lo (reuse z) = (Axis.columns t (painted t I K) job.x).lo z ∧
      (Axis.columns t (painted t J G) x).hi (reuse z) = (Axis.columns t (painted t I K) job.x).hi z) :
    Covered job x w (west ++ east) := by
  obtain ⟨l,r,past,now⟩ := job.post.model.span
  have st : Stable job relabel l r :=
    ⟨past,now,fun _ _ => keep _,fun _ _ => keep _,.inr (keep _)⟩
  filter_upwards [active,preserved,marg,models (before job).logical,models_before logic]
    with t valid eq away m n cols past
  have step : Passage job x w ls rs pre post west east l r t cols :=
    ⟨ret,st,interval,recast m past,n,away cols past,fun z mz =>
      ⟨(eq z mz).1.trans (column m past (ret.was mz)).1,
        (eq z mz).2.trans (column m past (ret.was mz)).2⟩,valid⟩
  exact ⟨step.safe graph,step.options graph keep⟩

end PinCourse.Wing
end DCH.Unified.Merger.PhysMergerFinal.Finish
