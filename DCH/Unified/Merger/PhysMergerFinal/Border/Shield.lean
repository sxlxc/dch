module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Guards
public import DCH.Merger.JoinedStreak
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Border
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion Refine Start.Decode
open GuardWindowBridge Schedule
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)}
  {p q : SiteEnd S T H} {s : PayloadState S} {j : Refine.Job S T H} {tab : CandidateTable S}
  {os out : List Op} {rs : List (Report S T H)} {bs : List (StoredBand S T H)}
  {es : List (PhaseEvent S T H)} {zs : List SiteData} {events : List Event}



open PacketSite SplitterFast Splitter Splitter.ClosedTree
open FingerTree24Mut (Item)
open FingerTree24SplitJoin (Rep)
variable {x : SiteData} {a f : Heap} {u y : ArchivePath.State}
  {c : ProtectedColoring x.entries.length}


open DisjointCoreCreate.Payload (Path entry key)
open FingerTree24Mut (Step)
open CertRefine
variable {vs : List Loc} {b : Heap} {left right : Bool} {w : SiteData} {r : ℝ}


variable {z : SiteData} {V : Finset Point}
  {P Q : PointCertificate V T H} {A B : PointCertificate S T H}
  {e d : EdgeEquality V T H}
  {source : CandidateTable V}

def Inside (x : SiteData) (τ : Params) (T : Finset Point) (H : Finset Shortcut) :=
  ∀ v ∈ x.inner.map (Loc.eval τ), v ∈ interior (clippedRegion (upperClosure T) H)

def Below (x : SiteData) (τ : Params) (e : EdgeEquality V T H) :=
  ∀ v ∈ x.inner.map (Loc.eval τ), v ∈ upperVertices V ∧ v.1 < e.point.1

def Beyond (w : SiteData) (τ : Params) (d : EdgeEquality V T H) :=
  ∀ v ∈ w.inner.map (Loc.eval τ), v ∈ upperVertices V ∧ d.point.1 < v.1

theorem old_left (arc : Archived source (.selected P) (.equality e))
    (items : arc.saved.rows.items.map SiteInput.p = x.inner.map (Loc.eval τ)) :
    Below x τ e := by
  intro u m
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (items.symm ▸ m)
  exact ⟨v.ray.vertex,(arc.valid.1.contained v hv).2.lt_of_ne (e.no_vertex v.ray.vertex)⟩

theorem old_right (arc : Archived source (.equality d) (.selected Q))
    (items : arc.saved.rows.items.map SiteInput.p = w.inner.map (Loc.eval τ)) :
    Beyond w τ d := by
  intro u m
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (items.symm ▸ m)
  exact ⟨v.ray.vertex,(arc.valid.1.contained v hv).1.lt_of_ne (d.no_vertex v.ray.vertex).symm⟩

theorem Joined.shield (joined : Joined x w vs z)
    (lo : z.lo.matches τ false (.selected A)) (hi : z.hi.matches τ true (.selected B))
    (len : x.keys.length = x.inner.length)
    (items : z.inner = x.inner ++ vs ++ w.inner)
    (shrink : upperClosure S ⊆ upperClosure V)
    (sameP : P.origin = A.origin) (sameQ : Q.origin = B.origin)
    (before : P.origin.1 < e.point.1) (gap : e.point.1 < d.point.1)
    (after : d.point.1 < Q.origin.1) (lc : Below x τ e) (rc : Beyond w τ d)
    (left : Inside x τ T H) (right : Inside w τ T H) :
    Stamp.Guards τ S T H z := by
  apply joined.guards lo hi len items
  · intro v m blue
    have pre := lc v.p m
    have sub := left v.p m
    obtain ⟨old,orig⟩ := PointCertificate.exists_at pre.1 sub
    obtain ⟨now,origin⟩ := PointCertificate.exists_at v.ray.vertex sub
    have cut := inner_replace_extents old now (orig.trans origin.symm) shrink
    have far := separated_by_contacts old Q e d (by rw [orig];exact pre.2) gap after
    have shift := inner_replace_extents Q B sameQ shrink
    simp only [SiteEnd.blueExit,siteBlue,Option.mem_def,Option.some.injEq,exists_eq_left'] at blue
    have test : leftShadowTest now.rays B.left := by
      simpa only [leftShadowTest,(now.rays.directions_congr v.ray origin).2,origin] using blue
    exact (cut.2.trans_lt (far.trans_le shift.1)).not_ge ((leftTest_iff now B).mp test)
  intro v m red
  have pre := rc v.p m
  have sub := right v.p m
  obtain ⟨old,orig⟩ := PointCertificate.exists_at pre.1 sub
  obtain ⟨now,origin⟩ := PointCertificate.exists_at v.ray.vertex sub
  have cut := inner_replace_extents old now (orig.trans origin.symm) shrink
  have far := separated_by_contacts P old e d before gap (by rw [orig];exact pre.2)
  have shift := inner_replace_extents P A sameP shrink
  simp only [SiteEnd.redExit,siteRed,Option.mem_def,Option.some.injEq,exists_eq_left'] at red
  have test : rightShadowTest now.rays A.right := by
    simpa only [rightShadowTest,(now.rays.directions_congr v.ray origin).1,origin] using red
  exact (shift.2.trans_lt (far.trans_le cut.1)).not_ge ((rightTest_iff A now).mp test)

end DCH.Unified.Merger.PhysMergerFinal.Border
