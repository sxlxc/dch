module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseSeekFacts
import Mathlib.Tactic

/-! Classify each raw vertex in a historical extent, including a live defining tip. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Seek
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
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}



open SpineCore.Init Overlay Start.Fixed
variable {J A : Inputs} {G : Finset Point} {name : TieBookWrapper.Name}
  {e : BoundRec} {job : Job} {east high : Bool} {pt : Point}
  {m : ℝ} {ll rr : Option Loc} {ray : Line}

namespace ProbeFacts

theorem vert (a : ProbeFacts x A τ d) (mv : v ∈ x.lane d) :
    v.eval τ ∈ upperVertices (A.side d).toFinset := by
  rw [←mem_upperChain,←a.legal.side_canonical,←(a.cert.directions d).source]
  exact List.mem_map_of_mem mv

theorem ordered (a : ProbeFacts x A τ d) :
    (x.lane d).Pairwise (fun u v => (u.eval τ).1 < (v.eval τ).1) := by
  have order := upperChain_increasing (A.side d).toFinset
  rwa [←a.legal.side_canonical,←(a.cert.directions d).source,List.pairwise_map] at order

theorem tag_eq (a : ProbeFacts x A τ d) (mc : c ∈ x.cuts d)
    (mv : v ∈ x.lane d) (tip : z.point ∈ [c.left.point,c.right.point])
    (same : v.eval τ = z.eval τ) : v.point = z.point := by
  have mem : z.point ∈ (x.lane d).map Loc.point := by
    by_contra miss
    apply a.tips _ mc _ tip miss
    change z.eval τ ∈ upperClosure (A.side d).toFinset
    rw [←same]
    exact (a.vert mv).1
  obtain ⟨u,mu,eq⟩ := List.mem_map.mp mem
  have inj : ((x.lane d).map (Loc.eval τ)).Nodup :=
    List.pairwise_map.mpr (a.ordered.imp (fun m e => m.ne (congrArg Prod.fst e)))
  have eq' : v.eval τ = u.eval τ :=
    same.trans (congrArg (TaggedPoint.eval τ) eq.symm)
  exact (congrArg Loc.point (List.inj_on_of_nodup_map inj mv mu eq')).trans eq

theorem membership (a : ProbeFacts x A τ d) (mc : c ∈ x.cuts d)
    (mv : v ∈ x.lane d) (eq : w = ⟨c.left.eval τ,c.right.eval τ,(a.cert.directions d).valid c mc⟩) :
    (v.eval τ).1 ∈ w.extent (upperClosure (A.side d).toFinset) ↔
       v.shortcut = some c.addr ∨ v.point = c.left.point ∨ v.point = c.right.point := by
  have vert := a.vert mv
  have eval : c.symbolic.evalOption τ = some w := by
    rw [eq]
    exact SymShortcut.evalOption_eq_some rfl rfl
  have mark : v.shortcut = some c.addr ↔ w.height (v.eval τ).1 < (v.eval τ).2 := by
    rw [(a.cert.directions d).owners _ mv _ mc]
    simp [eval]
  have iff_ : (v.eval τ).1 ∈ w.extent (upperClosure (A.side d).toFinset) ↔
      w.height (v.eval τ).1 ≤ (v.eval τ).2 := by
    change ((v.eval τ).1,w.height (v.eval τ).1) ∈ upperClosure _ ↔ _
    rw [closure_iff_roof]
    exact ⟨fun h => h.2.trans_eq (RoofSite.vertex_height vert).symm,
      fun le => ⟨(closure_iff_roof.mp vert.1).1,le.trans_eq (RoofSite.vertex_height vert)⟩⟩
  rw [iff_,mark]
  refine ⟨fun hit => hit.lt_or_eq.imp_right ?_,?_⟩
  · intro same
    rw [eq] at same
    rcases a.third _ mc _ mv same.symm with h|h
    · exact .inl (a.tag_eq mc mv List.mem_cons_self h)
    exact .inr (a.tag_eq mc mv (.tail _ List.mem_cons_self) h)
  rintro (strict|left|right)
  · exact strict.le
  · have eq' : v.eval τ = w.left := by rw [eq];exact congrArg (TaggedPoint.eval τ) left
    rw [eq']
    simp [Shortcut.height]
  have eq' : v.eval τ = w.right := by rw [eq];exact congrArg (TaggedPoint.eval τ) right
  rw [eq']
  simp [Shortcut.height,edgeSlope,div_mul_cancel₀ _ (sub_pos.mpr w.ordered).ne']

end ProbeFacts

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Seek
