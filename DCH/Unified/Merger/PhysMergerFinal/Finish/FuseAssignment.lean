module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseRedistribute
import Mathlib.Tactic

/-! The pin invariant survives repeated chord replacement on an explicitly relabelled spine. -/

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
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}


open SpineCore

variable {τ : Params} {C E : Columns}

theorem allowed_of_assigned (a : Assigned x τ C h) : Allowed x h := by
  intro v mv row lk
  exact (a v mv row lk).imp_right And.left

theorem Model.allowed (m : Model x (rinse h vs) root d l r vs gone cs k c g)
    (a : State x root h) (lane : x.lane d = span pre l vs r tail)
    (east : r.shortcut = none) (pins : Allowed x h) :
    Allowed (result x d cs c vs) g := by
  intro v mv row rd
  rw [result,all_] at mv
  change v ∈ x.all.map (paint c.addr vs) at mv
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mv
  by_cases zero : row 8 = .nil
  · exact .inl zero
  obtain ⟨w,lk,eq,enabled⟩ := m.pin a lane east mu rd zero
  exact .inr (enabled ((pins u mu w lk).resolve_left (eq ▸ zero)))

theorem Model.assigned (m : Model x (rinse h vs) root d l r vs gone cs k c g)
    (a : State x root h) (lane : x.lane d = span pre l vs r tail)
    (east : r.shortcut = none) (pins : Assigned x τ C h)
    (move : ∀ z ∈ spine x, ∃ w ∈ spine (result x d cs c vs),
      w.addr = z.addr ∧ E.lo w = C.lo z ∧ E.hi w = C.hi z ∧ w.polarity = z.polarity) :
    Assigned (result x d cs c vs) τ E g := by
  intro v mv row rd
  rw [result,all_] at mv
  change v ∈ x.all.map (paint c.addr vs) at mv
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mv
  by_cases zero : row 8 = .nil
  · exact .inl zero
  obtain ⟨w,lk,eq,enabled⟩ := m.pin a lane east mu rd zero
  obtain ⟨active,z,mz,ptr,mem,side⟩ := (pins u mu w lk).resolve_left (eq ▸ zero)
  obtain ⟨z',mz',addr,lo,hi,pol⟩ := move z mz
  refine .inr ⟨enabled active,z',mz',by rw [addr,eq,ptr],?_,by rw [pol];exact side⟩
  rw [lo,hi]
  exact mem

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
