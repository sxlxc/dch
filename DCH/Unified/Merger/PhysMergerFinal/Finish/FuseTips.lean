module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FusePinned
import Mathlib.Tactic

/-! Every tip of a chord in a disjoint family is unmarked. A physical
jump thus lands on an exposed locator, including when two old cuts are
separated by just one ordinary edge. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {τ : Params} {J : Inputs}

theorem chord_geometry (mc : c ∈ x.cuts d) (br : Bracket (x.lane d) c l r)
    (ends : Chords x d) (facts : CutFacts x J τ d) (legal : J.Legal)
    (lane : (x.lane d).map (Loc.eval τ) = J.side d) :
    ∃ k ∈ x.family τ d, k.left = l.eval τ ∧ k.right = r.eval τ ∧
      k.extent (upperClosure (J.side d).toFinset) = Set.Icc (l.eval τ).1 (r.eval τ).1 := by
  let k : Shortcut := ⟨c.left.eval τ,c.right.eval τ,facts.valid c mc⟩
  have ev : c.symbolic.evalOption τ = some k := SymShortcut.evalOption_eq_some rfl rfl
  have kl : k.left = l.eval τ := congrArg (TaggedPoint.eval τ) (br.leftTip (ends _ mc).1).symm
  have kr : k.right = r.eval τ := congrArg (TaggedPoint.eval τ) (br.rightTip (ends _ mc).2).symm
  have vert (y) (m : y ∈ x.lane d) : y.eval τ ∈ upperVertices (J.side d).toFinset := by
    rw [←mem_upperChain,←legal.side_canonical,←lane]; exact List.mem_map_of_mem m
  refine ⟨k,List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,mc,ev⟩),kl,kr,?_⟩
  rw [k.extent_of_vertices (kl.symm ▸ vert _ br.left) (kr.symm ▸ vert _ br.right),kl,kr]

theorem free_tip (a : State x root h) (geo : Geometry x I)
    (mc : c ∈ x.cuts d) (br : Bracket (x.lane d) c l r) (tip : v = l ∨ v = r) :
    v.shortcut = none := by
  have mv : v ∈ x.lane d := by rcases tip with rfl|rfl;exact br.left;exact br.right
  cases m : v.shortcut with
  | none => rfl
  | some i =>
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp (a.marks d _ mv i m)
    obtain ⟨y,z,other,_⟩ := a.guards d _ mu
    obtain ⟨τ,⟨_,run⟩,⟨legal,lanes⟩,facts⟩ := (other.run.and (geo.lanes.and geo.facts)).exists
    obtain ⟨k,mk,kl,kr,ex⟩ := chord_geometry mc br (geo.chords d) (facts d) legal (lanes d)
    obtain ⟨j,mj,jl,jr,ext⟩ := chord_geometry mu other (geo.chords d) (facts d) legal (lanes d)
    have mid := (run _ mv).mp m
    have lt : (l.eval τ).1 < (r.eval τ).1 := kl ▸ kr ▸ k.ordered
    have ne : k ≠ j := by
      rintro rfl
      rcases tip with rfl|rfl
      · exact mid.1.ne (congrArg Prod.fst (jl.symm.trans kl))
      exact mid.2.ne (congrArg Prod.fst (kr.symm.trans jr))
    have dis := (facts d).apart mk mj ne
    change Disjoint (k.extent _) (j.extent _) at dis
    rw [ex,ext] at dis
    exfalso
    refine Set.disjoint_left.mp dis ?_ (show (v.eval τ).1 ∈ Set.Icc _ _ from ⟨mid.1.le,mid.2.le⟩)
    rcases tip with rfl|rfl
    · exact ⟨le_rfl,lt.le⟩
    exact ⟨lt.le,le_rfl⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
