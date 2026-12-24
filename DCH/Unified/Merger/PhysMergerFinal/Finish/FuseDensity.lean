module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseBounds
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseSchedule
import Mathlib.Tactic


@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical

open Historical DisjointCoreWindow
set_option maxHeartbeats 600000
variable {S T : Finset Point} {H R : Finset Shortcut}
  {ss us : List SiteData} {τ : Params} {m : MarkerGap S T H} {z : Point}

open CreateShortcuts Set Overlay GuardIndex
variable {K N : Finset Shortcut} {E F : Finset Point} {Z : Set ℝ}
  {gs : List (MarkerGap S T H)} {α β : ℝ}

theorem agree_zone {x : ℝ} (same : Agrees T H N x)
    (span : Spans (UpperChain (discretize T N)) x) (zone : x ∈ forwardZone S T N) :
    x ∈ forwardZone S T H := by
  let p := (x,roof (UpperChain S) x)
  have mem : p ∈ upperClosure (discretize T N) := closure_iff_roof.mpr ⟨span,zone⟩
  rw [discretize_exact] at mem
  have goal : p ∈ clippedRegion (upperClosure T) H := by
    obtain ⟨base,cuts⟩ := mem_clippedRegion.mp mem
    refine mem_clippedRegion.mpr ⟨base,fun k mk => ?_⟩
    by_contra! bad
    obtain ⟨u,le,inside⟩ := base
    have hit : x ∈ k.extent (upperClosure T) := ⟨u,bad.le.trans le,inside⟩
    exact bad.not_ge (cuts k ((same.cuts k hit).mp mk))
  rw [←discretize_exact] at goal
  exact (closure_iff_roof.mp goal).2

theorem Restored.preserves (p : Restored H N gs)
    (old : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T))
    (clear : ∀ m ∈ gs, ∀ q ∈ E, q.1 ∉ m.slab) :
    Historical.Preserves S T H N E :=
  ⟨old,p.active,p.apart,fun z hit =>
    ((p.exterior z.1 (fun m mm => clear m mm z hit)).contacts z rfl).mp⟩

theorem Restored.passes (p : Restored K N gs) (old : Apart T H)
    (m : MarkerGap S T H) (mm : m ∈ gs) : Chord.passes m N := by
  intro u hu v hv y hy z hz e he uv vy yz ze bound
  have keep {f : Point} (ix : f.1 ∈ m.slab) := ((p.interior m mm _ ix).vertices f rfl).mpr
  obtain ⟨l,r⟩ := bound
  exact pass m (effect_apart m old)
    u (keep ⟨l,(uv.trans (vy.trans (yz.trans ze))).trans r⟩ hu)
    v (keep ⟨l.trans uv,(vy.trans (yz.trans ze)).trans r⟩ hv)
    y (keep ⟨l.trans (uv.trans vy),(yz.trans ze).trans r⟩ hy)
    z (keep ⟨l.trans (uv.trans (vy.trans yz)),ze.trans r⟩ hz)
    e (keep ⟨l.trans (uv.trans (vy.trans (yz.trans ze))),r⟩ he)
    uv vy yz ze ⟨l,r⟩

def outside (gs : List (MarkerGap S T H)) := {x : ℝ | ∀ m ∈ gs, x ∉ m.slab}

theorem Restored.spacing (p : Restored H N gs) (old : Apart T H)
    (ends : ∀ m ∈ gs, m.lo ∈ E ∧ m.hi ∈ E)
    (wings : SpliceView.SpacedOn T H E (forwardZone S T H ∩ outside gs)) :
    SpliceView.SpacedOn T N E (forwardZone S T N) := by
  intro u hu m hm y hy z hz e he um my yz ze zone left right
  by_contra miss
  have width := ((um.trans my).trans (yz.trans ze)).le
  have off : Icc u.1 e.1 ⊆ outside gs := by
    intro x pos j mj inside
    have before : j.lo.1 < u.1 :=
      lt_of_not_ge fun ge => miss ⟨_,(ends _ mj).1,ge,inside.1.le.trans pos.2⟩
    have later : e.1 < j.hi.1 :=
      lt_of_not_ge fun ge => miss ⟨_,(ends _ mj).2,pos.1.trans inside.2.le,ge⟩
    exact p.passes old _ mj _ hu _ hm _ hy _ hz _ he um my yz ze ⟨before,later⟩
  have start : u ∈ upperClosure (discretize T N) := by rw [discretize_exact]; exact hu.1
  have stop : e ∈ upperClosure (discretize T N) := by rw [discretize_exact]; exact he.1
  have prev {f : Point} (ix : f.1 ∈ Icc u.1 e.1) := ((p.exterior _ (off ix)).vertices f rfl).mpr
  exact miss (wings u (prev ⟨le_rfl,width⟩ hu) m (prev ⟨um.le,(my.trans (yz.trans ze)).le⟩ hm)
    y (prev ⟨(um.trans my).le,(yz.trans ze).le⟩ hy) z (prev ⟨((um.trans my).trans yz).le,ze.le⟩ hz)
    e (prev ⟨width,le_rfl⟩ he) um my yz ze (fun _ ix =>
      ⟨agree_zone (p.exterior _ (off ix)) (span_between start stop ix) (zone ix),off ix⟩)
    left right)

theorem Restored.scheduled (p : Restored H N gs) (old : Apart T H)
    (plan : MarkerSchedule (forwardZone S T H) α β E gs) :
    SpliceView.SpacedOn T N E (forwardZone S T N) := by
  apply p.spacing old plan.ends
  intro u hu m hm y hy z hz e he um my yz ze domain left right
  by_contra miss
  have inside := domain ⟨(um.trans my).le,(yz.trans ze).le⟩
  obtain ⟨s,ms,lo,hi⟩ := plan.middle (um.trans my) (yz.trans ze) inside.1 left right miss
  exact inside.2 s ms ⟨lo.trans (um.trans my),(yz.trans ze).trans hi⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
