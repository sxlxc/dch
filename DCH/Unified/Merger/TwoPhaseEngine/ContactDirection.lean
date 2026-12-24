module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactResult
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Contact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open scoped Classical

variable {s t u : State} {f : Heap} {q : Exact.Query} {east pick : Bool} {τ : Params}

open Refine
variable {S T : Finset Point} {H : Finset Shortcut} {W : EdgeWindows S (discretize T H)}
  {x : Data} {sd : Bool} {out : Point → Loc} {w : Loc} {lo hi : ℝ}
  {e g : EdgeEquality S T H}

structure Input (x : Data) (sd : Bool) (f : Heap) (τ : Params)
    (S T : Finset Point) (H : Finset Shortcut) (out : Point → Loc) : Prop where
  lane : LaneAccess x sd f τ S
  other : LaneAccess x (!sd) f τ T
  paths : ∀ dir, Wing.RawPath dir T τ f out
  mem : ∀ a ∈ ClippedChain T ∅, out a ∈ x.lane (!sd)
  cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T)
  signs : Signs τ (x.lane sd) (x.lane (!sd))
  gp : GeneralPosition (S ∪ T : Finset Point)
  dis : Disjoint S T

def Cost (east : Bool) (e g : EdgeEquality S T H) (p : Point) :=
  12 + Limit east S T p.1 (if east then g else e).point.1

def Found (x : Data) (sd : Bool) (f : Heap) (τ : Params) (east : Bool)
    (e : EdgeEquality S T H) (s : State) :=
  ∃ q, Result f east τ (x.lane sd) (x.lane (!sd)) T e s q

theorem Input.locate (input : Input x sd f τ S T H out)
    (roof : RoofSite S T (discretize T H) H lo hi)
    (hit : Discovered W lo (w.eval τ).1 hi e g)
    (mw : w ∈ x.lane sd) (found : Wing.Found true T ∅ τ out w s)
    (ptr : bankRegs s 6 = .ptr w.cache) (inc : CertRefine.Seed.Contains f s.heap) (east : Bool) :
    ∃ t, (startScan east).Runs s t (Cost east e g (w.eval τ)) s.size ∧
      Hardware.Audited (startScan east) s t (Cost east e g (w.eval τ)) s.size ∧
      t.heap = s.heap ∧ Found x sd f τ east (if east then g else e) t := by
  let target := if east then g else e
  have opp : Opposite S T T := ⟨input.gp,input.dis,upperVertices_subset _⟩
  have h := discover hit roof input.cuts input.signs input.lane.pin.caches input.other.pin.caches east
  have range : target.point.1 ∈ Set.Icc lo hi := by
    have a := hit.left
    have b := hit.right
    have le := a.2.trans b.1
    unfold target
    split
    · exact ⟨a.1.trans le.le,b.2⟩
    exact ⟨a.1,le.le.trans b.2⟩
  have vert : w.eval τ ∈ upperVertices S := by
    apply mem_upperChain.mp
    rw [←input.lane.chain.order]
    exact List.mem_map_of_mem mw
  obtain ⟨loc,inv,both⟩ := direct_road input.lane w
  have top := both east
  have bot := raw_road (input.paths east) input.mem
  obtain ⟨a,b,cd,start⟩ := start_outer found (input.paths true) opp vert ptr east
  obtain ⟨z,arc⟩ := next_arc vert h.width (inner target)
  have ab : Starts east S (w.eval τ).1 (w.eval τ) z := ⟨arc,le_rfl,arc.points.2.2⟩
  rw [←inv _ mw] at start
  have height := raw_height input.cuts roof target range
  obtain ⟨t,l,r,u,v,run,audit,hp,one,two,bank⟩ := h.start top bot ab cd (inner target)
    ((discretize_innerSpan _).mp (roof.outerSpan _ range)) (fun _ m => target.no_vertex m)
    (opp.miss target height) start inc
  exact ⟨_,run,audit,hp,result top bot input.lane.pin.caches input.other.pin.caches
    opp height one two bank⟩

end DCH.Unified.Merger.TwoPhaseEngine.Contact
