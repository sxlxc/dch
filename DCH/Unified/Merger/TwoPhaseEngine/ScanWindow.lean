module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanPresent
public import DCH.Unified.Merger.TwoPhaseEngine.ClippedSetupBase
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}

open Contact (Bank)
open GuardWindowBridge Schedule
variable {bottom : Word} {W : EdgeWindows S (discretize T H)} {more : List (Job S T H)}
  {events : List Event} {extra : Bank} {out : Triple} {after_ cost k limit : ℕ}
  {q : PayloadQuery j.state j.a j.d}


theorem raw_window (lane : LaneAccess x sd h τ T) (span : InnerSpan (UpperChain T) c.origin.1) :
    ∃ v : ColumnRay.Window, v.all = x.lane sd ∧
      Adjacent (ClippedChain T ∅) (v.l.eval τ) (v.r.eval τ) ∧ Exact.Bracket τ v c.origin := by
  have sorted := upperChain_increasing T
  rw [←lane.chain.order,List.pairwise_map] at sorted
  rw [←lane.chain.order] at span
  obtain ⟨⟨_,ml,lt⟩,_,mr,gt⟩ := span
  obtain ⟨a,ma,rfl⟩ := List.mem_map.mp ml
  obtain ⟨b,mb,rfl⟩ := List.mem_map.mp mr
  obtain ⟨v,all,br⟩ := Exact.bracket_exists sorted
    (show Exact.Spans (x.lane sd) τ c.origin from ⟨⟨_,ma,lt.le⟩,_,mb,gt⟩)
  refine ⟨v,all,?_,br⟩
  have shape : UpperChain T = v.before.map (Loc.eval τ) ++
      v.l.eval τ :: v.r.eval τ :: v.after_.map (Loc.eval τ) := by
    rw [←lane.chain.order,←all]
    simp [Window.all,ColumnRay.Window.left,ColumnRay.Window.right]
  rw [Contact.raw_chain]
  apply SourceFace.adjacent (e:=⟨v.l.eval τ,v.r.eval τ⟩) _ (br.left.trans_lt br.right)
  rw [shape,edges_append];exact List.mem_append_right _ List.mem_cons_self

/-- Both starts of a raw bracket are consecutive physical addresses. -/
theorem raw_starts {v : ColumnRay.Window} (pin : PinnedLane x h sd)
    (inc : Seed.Contains h t.heap) (all : v.all = x.lane sd) :
    Wing.Starts t.heap v.l v.r (.ptr v.l.addr) (.ptr v.r.addr) := by
  obtain ⟨row,rd,nxt,_⟩ := pin.links v.before v.l (v.r :: v.after_)
    (by simpa [Window.all,ColumnRay.Window.left,ColumnRay.Window.right] using all.symm)
  exact ⟨row,inc _ _ rd,by rw [ite_eq_left (show row 1 = .ptr v.r.addr from nxt)];exact ⟨rfl,rfl⟩⟩

def RawRoutes (x : Data) (sd : Bool) (τ : Params) (h : Heap)
    (S T : Finset Point) (H : Finset Shortcut) :=
  ∀ {s t : State} {j : Job S T H} {w g n i l r} {c : PointCertificate S T H}
    {q : PayloadQuery j.state j.a j.d} {v : ColumnRay.Window},
    Source x sd τ s j w g n → Fork s t j w g n i l r → Pending x sd τ j →
    ∀ free : q.colors.Uncolored (i+1), Fits j c i free.real.2 →
    Seed.Contains h (g.erase j.z.addr) → v.all = x.lane (!sd) →
    Exact.Bracket τ v c.origin →
    Wing.Setup x (!sd) τ (g.erase j.z.addr) c l true →
    Wing.Setup x (!sd) τ (g.erase j.z.addr) c r false →
    ∃ ls rs lo hi,
      Wing.Route x (!sd) τ (g.erase j.z.addr) c (Wing.full l) true (.ptr v.l.addr) v.left ls lo ∧
      Wing.Route x (!sd) τ (g.erase j.z.addr) c (Wing.full r) false (.ptr v.r.addr) v.right rs hi ∧
      Wing.WallOn x (!sd) lo ∧ Wing.WallOn x (!sd) hi

theorem Fork.normalWindow (fork : Fork s t j w g n i l r)
    (pre : Layout base s (j::js) [] bottom) (data : ScanData x sd τ h S T H loc)
    (access : Contact.AccessPath x (!sd) h τ T H loc)
    (exactRows : PinnedLane.Explicit x h (!sd)) (inc : Seed.Contains h base)
    (pending : Pending x sd τ j) (model : RoofSite S T (discretize T H) H j.a.point.1 j.d.point.1)
    (free : q.colors.Uncolored (i+1)) (fit : Fits j c i free.real.2) :
    NormalWindow x sd τ loc c t.heap l r := by
  have sub : Seed.Contains h (g.erase j.z.addr) := fun _ _ lk => fork.interior pre _ _ (inc _ _ lk)
  obtain ⟨west,east⟩ := fork.setup_base pending data.contact.lane sub free fit
  obtain ⟨endsL,endsR⟩ := fork.ends pending data.contact.lane sub free
  have lane := data.contact.other
  obtain ⟨v,all,edge,br⟩ := raw_window (c:=c) lane ((discretize_innerSpan _).mp
    (model.outerSpan _ ⟨fit.2.1.1.le,fit.2.2.1.le⟩))
  obtain ⟨_,_,_,branch,_⟩ := fork
  have through : Seed.Contains h t.heap := fun _ _ lk => branch.sub _ _ (sub _ _ lk)
  have ml : v.l ∈ x.lane (!sd) := by rw [←all];simp [Window.all,ColumnRay.Window.left]
  have mr : v.r ∈ x.lane (!sd) := by rw [←all];simp [Window.all,ColumnRay.Window.right]
  refine ⟨v,h,edge,access.inverse _ ml,access.inverse _ mr,br,?_,
    ⟨data.clipped.1,data.clipped.2,through,all,br,west,east,endsL,endsR,
      branch.left,branch.right,branch.separate,?_⟩⟩
  · rw [all,←lane.chain.order]
    exact fun _ m => List.mem_map_of_mem m
  intro row read
  obtain ⟨_,_,eq⟩ := List.append_of_mem ml
  obtain ⟨_,lk,_,_,_,mark⟩ := lane.pin.links _ _ _ eq
  cases Option.some.inj (read.symm.trans lk)
  exact exactRows.exact ml read mark

end DCH.Unified.Merger.TwoPhaseEngine.Refine
