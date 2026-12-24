module
public import DCH.Unified.Merger.TwoPhaseEngine.WingOverlay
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

theorem overlay_path (live : LiveGraph x r base g tab) (ov : SpineOverlay x g h)
    (dir : Direction τ J x d) (legal : J.Legal) (chords : Chords x d) (fallback : Loc) :
    ∃ loc, (∀ p ∈ x.lane d, loc (p.eval τ) = p) ∧
      (∀ a ∈ ClippedChain U F, loc a ∈ x.lane d) ∧
      ∀ east, Path east U F τ h loc := by
  have chain := dir.source.trans (legal.side_canonical d)
  have nd : ((x.lane d).map (Loc.eval τ)).Nodup := by
    rw [chain];exact (upperChain_increasing _).imp fun lt eq => lt.ne (congrArg Prod.fst eq)
  let loc (z : Point) := if m : ∃ p ∈ x.lane d, p.eval τ = z then m.choose else fallback
  have inverse (p) (m : p ∈ x.lane d) : loc (p.eval τ) = p := by
    have yes : ∃ q ∈ x.lane d, q.eval τ = p.eval τ := ⟨_,m,rfl⟩
    rw [show loc (p.eval τ) = yes.choose from dite_eq_left yes]
    exact List.inj_on_of_nodup_map nd yes.choose_spec.1 m yes.choose_spec.2
  have info (a) (ma : a ∈ ClippedChain U F) : loc a ∈ x.lane d ∧ (loc a).eval τ = a := by
    have m := mem_upperChain.mpr (clipped_vertex live.graph dir legal chords ma)
    rw [←chain] at m
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp m
    rw [inverse _ mp];exact ⟨mp,rfl⟩
  have steps (a b) (edge : Adjacent (ClippedChain U F) a b) :
      Hop h true (loc a) (loc b) ∧ Hop h false (loc b) (loc a) := by
    rcases edge_cases live.graph dir legal chords edge with adj|⟨c,mc,ea,eb⟩
    · obtain ⟨p,q,pair,rfl,rfl⟩ := from_adjacent chain adj
      rw [inverse _ pair.mem.1,inverse _ pair.mem.2]
      exact ordinary_hop live ov pair (no_link live.graph dir pair.mem.1 edge.1)
        (no_link live.graph dir pair.mem.2 edge.2.1)
    obtain ⟨l,r,br,row,rd,left_,right_⟩ := ov.endpoints d c mc
    have ml := br.left
    have mr := br.right
    have pl := br.leftTip (chords c mc).1
    have pr := br.rightTip (chords c mc).2
    have el : l.eval τ = a := (congrArg (TaggedPoint.eval τ) pl).trans ea
    have er : r.eval τ = b := (congrArg (TaggedPoint.eval τ) pr).trans eb
    rw [←el,←er,inverse _ ml,inverse _ mr]
    constructor
    · apply jump (east:=true) live ov dir legal chords mc ml pl
      intro other lk
      obtain rfl := Option.some.inj (lk.symm.trans rd)
      exact right_
    apply jump (east:=false) live ov dir legal chords mc mr pr
    intro other lk
    obtain rfl := Option.some.inj (lk.symm.trans rd)
    exact left_
  refine ⟨loc,inverse,fun z m => (info z m).1,fun east =>
    ⟨fun z m => (info z m).2,fun z m => (cache_fields live ov (info z m).1).1,?_⟩⟩
  intro a b arc
  cases east
  · exact (steps b a arc).2
  exact (steps a b arc).1

/-- One eventual sign certificate serves both walks on the overlay. -/
theorem overlay_signs (x : Data) (d : Bool) (w : Loc) :
    ∀ᶠ τ in levels, ∀ (J : Inputs) (loc : Point → Loc),
      (∀ a ∈ ClippedChain (J.side d).toFinset (x.family τ d), loc a ∈ x.lane d) →
      ∀ a ∈ ClippedChain (J.side d).toFinset (x.family τ d),
        Exact.XSign true (Exact.point w) τ (loc a) := by
  filter_upwards [Exact.slice_signs true (Exact.point w) (x.lane d)] with τ signs
  exact fun _ _ mem a m => signs.1 _ (mem a m)

end Wing

end DCH.Unified.Merger.TwoPhaseEngine
