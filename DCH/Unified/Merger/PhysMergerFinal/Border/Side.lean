module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Shield
public import DCH.Merger.ReestablishAnchorColors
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


open Historical

theorem inside {a b : SiteEnd V T H}
    (arc : Archived source a b)
    (items : arc.saved.rows.items.map SiteInput.p = x.inner.map (Loc.eval τ))
    (model : RoofSite V T (discretize T H) H a.point.1 b.point.1)
    (gp : GeneralPosition (V ∪ T : Finset Point)) (dis : Disjoint V T)
    (cuts : ∀ h ∈ H, h.Local (upperClosure V) (upperClosure T)) :
    Inside x τ T H := by
  intro v m
  obtain ⟨u,mem,rfl⟩ := List.mem_map.mp (items.symm ▸ m)
  exact anchor_inside arc model gp dis cuts u.ray.vertex (arc.valid.1.contained _ mem)

theorem Joined.extendLeft {d : EdgeEquality S T H} (joined : Joined x w vs z)
    (lo : z.lo.matches τ false p) (hi : z.hi.matches τ true (.equality d))
    (len : x.keys.length = x.inner.length) (empty : w.inner = [])
    (items : z.inner = x.inner ++ vs ++ w.inner) : Stamp.Guards τ S T H z :=
  joined.guards lo hi len items (by simp [SiteEnd.blueExit,siteBlue]) (by simp [empty])

theorem Joined.extendRight {e : EdgeEquality S T H} (joined : Joined x w vs z)
    (lo : z.lo.matches τ false (.equality e)) (hi : z.hi.matches τ true q)
    (len : x.keys.length = x.inner.length) (empty : x.inner = [])
    (items : z.inner = x.inner ++ vs ++ w.inner) : Stamp.Guards τ S T H z :=
  joined.guards lo hi len items (by simp [empty]) (by simp [SiteEnd.redExit,siteRed])

theorem matched_wing {a b : SiteEnd V T H}
    (arc : Archived source a b)
    (items : arc.saved.rows.items.map SiteInput.p = x.inner.map (Loc.eval τ))
    (l : SameSourceEnd a p) (r : SameSourceEnd b q)
    (shrink : upperClosure S ⊆ upperClosure V)
    (sub : Inside x τ T H)
    (guards : Stamp.Guards τ V T H x)
    (low : x.lo.matches τ false a) (high : x.hi.matches τ true b)
    (lo : z.lo.matches τ false p) (hi : z.hi.matches τ true q)
    (hd : z.handle = x.handle) (body : z.storage = x.storage) (cost : z.splitterPhi = x.splitterPhi)
    (es : z.entries = x.entries) (vs : z.inner = x.inner) : Stamp.Guards τ S T H z := by
  intro retained
  have old : Opening.Retained x := by
    obtain ⟨j,c,wrap⟩ := retained
    rw [hd,body,cost] at wrap
    refine ⟨j,?_⟩
    unfold Suspended
    rw [←es]
    exact ⟨c,wrap⟩
  obtain ⟨c,tree,tests⟩ := guards old
  have avail := tests a b low high _ items
  rw [←hd,←body,←cost] at tree
  suffices ∃ k, fastSplitter.closed z.handle z.entries k z.splitterPhi z.storage ∧
      k.redEnd.val = c.redEnd.val ∧ k.beforeBlue.val = c.beforeBlue.val by
    obtain ⟨k,hk,red,blue⟩ := this
    refine ⟨k,hk,?_⟩
    intro u v uo vo rows pts
    have er : p.redExit = u.redExit := Stamp.same_exit lo uo
    have eb : q.blueExit = v.blueExit := Stamp.same_exit hi vo
    rw [←er,←eb]
    rw [vs] at pts
    have same (i : ℕ) (h : i < rows.length) :
        ∃ h' : i < arc.saved.rows.items.length,
          (siteRed p.redExit rows[i] → siteRed a.redExit arc.saved.rows.items[i]) ∧
          (siteBlue q.blueExit rows[i] → siteBlue b.blueExit arc.saved.rows.items[i]) := by
      have pair := items.trans pts.symm
      have len := congrArg List.length pair
      simp only [List.length_map] at len
      have h' : i < arc.saved.rows.items.length := by omega
      have eq : arc.saved.rows.items[i].p = rows[i].p := by
        simpa only [List.getElem?_map,List.getElem?_eq_getElem h,List.getElem?_eq_getElem h',Option.map_some,Option.some.injEq] using congrArg (fun ys => ys[i]?) pair
      exact ⟨h',l.test_shrinks r shrink _ _ eq (sub _ (items ▸
        List.mem_map_of_mem (List.getElem_mem h')))⟩
    constructor
    · intro i h e hit
      obtain ⟨h',red',_⟩ := same i h
      exact avail.1 i h' (e.trans red) (red' hit)
    intro i h e hit
    obtain ⟨h',_,blue'⟩ := same i h
    exact avail.2 i h' (e.trans blue) (blue' hit)
  rw [es]
  exact ⟨c,tree,rfl,rfl⟩

end DCH.Unified.Merger.PhysMergerFinal.Border
