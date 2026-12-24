module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.SpineBack.PinBoth
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical

variable {x : Data} {base g h f k : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {I A : Inputs} {G : Finset Point} {u : Name} {d : Bool}
variable {w : Window}

open Axis Overlay Historical Set
variable {j : Heap}

theorem pinFinal (g : Graph x r base) (cert : BareCertificate τ A x) (pad : TieBookWrapper.Padded I A)
    (s : Shape τ A x c) (paths : ∀ d, Track x d (w.clipped d) (w.stop d))
    (frame : PinFrame x w τ A c h) {core}
    (pins : PinnedRows x tab w r core h j τ c) (d : Bool) : Pinned τ A x j c d := by
  intro P v mv eligible pos zone
  have dir := cert.directions d
  have m : v.eval τ ∈ upperVertices (A.side d).toFinset := by
    rw [←mem_upperChain,←pad.legal.side_canonical,←dir.source]
    exact List.mem_map_of_mem mv
  have ne (a : EdgeEquality (A.side (!d)).toFinset (A.side d).toFinset (x.family τ d)) :
      (v.eval τ).1 ≠ a.point.1 := by
    obtain ⟨b,e⟩ := P.strip.toGeometry.cross P.strip.lo P.strip.hi a (P.range a)
    rw [←e]
    exact b.no_vertex m
  obtain ⟨a,ld,z,mz,eq,lt⟩ := landing P.archive P.ordinary (s.bounds d)
    ⟨pos.1,pos.2.lt_of_ne (ne P.f)⟩ zone ne
  rw [←s.streams] at mz
  have hit := (List.mem_filter.mp mz).1
  have where_ : (v.eval τ).1 ∈ Ico (c.lo z) (c.hi z) := ⟨eq.le.trans ld.le,lt⟩
  refine ⟨_,ld,_,hit,eq,lt,?_⟩
  rcases frame d P v mv eligible pos zone z hit where_ with ⟨n,k⟩|⟨off,p⟩
  · apply pins.written d v n z k where_
    have side := beq_iff_eq.mp (List.mem_filter.mp mz).2
    rw [DisjointCoreFront.lane_side g mv,side]
    cases d <;> decide
  have out (b) : v ∉ w.clipped b := by
    intro mem
    have n := (paths b).sub.subset (List.mem_append_left _ mem)
    have same := (DisjointCoreFront.lane_side g n).symm.trans (DisjointCoreFront.lane_side g mv)
    exact off (same ▸ mem)
  rw [pins.kept _ (inAll mv) (out false) (out true)]
  exact p

theorem geometry (live : LiveGraph x r base g tab) (logic : BareLogical x I G u)
    (a : Ready x tab w I G r g h) (m : Cross.Model τ A I x c)
    (assigned : Assigned x τ c h) (frame : PinFrame x w τ A c h) (pins : PinnedRows x tab w r g h j τ c) :
    Geometry τ A x j c :=
  ⟨m.shape.order,m.shape.bounds,pinFinal live.graph m.cert m.pad m.shape a.paths frame pins,
    ownerLinks live logic m pins.owners,pins.assign assigned⟩

end DCH.Unified.Merger.SpineBack
