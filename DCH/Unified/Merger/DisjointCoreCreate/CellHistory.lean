module
public import DCH.Unified.Merger.DisjointCoreCreate.CellCost
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open Archive SymbolicCreate Bridge Anchors Back Bands
namespace Cell

inductive History (I : Inputs) (x : Data) (d : Bool) (r : ℝ) (f : Heap) :
    Heap → List SymGap → List SiteData → Prop
  | nil : History I x d r f f [] []
  | cons {gs g ss h k z} (tail : History I x d r f h gs ss)
      (add : Added I x d g h k ss z r) : History I x d r f k (g::gs) (z::ss)

variable {x : Data} {I J : Inputs} {t : Params} {d : Bool} {r : ℝ}
  {gs : List SymGap} {g : SymGap} {f h k : Heap} {z : SiteData} {ss : List SiteData}

theorem History.written (trace : History I x d r f h gs ss) (pr : Projection x I J t)
    (G : Finset Shortcut) (ok : Faithful I d t (J.side d).toFinset (J.side (!d)).toFinset G) :
    List.Forall₂ (Matches t (J.side d).toFinset (J.side (!d)).toFinset G)
      (gs.map (project t)) ss := by
  induction trace with
  | nil => exact .nil
  | cons _ a ih => exact .cons (a.matches pr G ok) ih

theorem Added.size (add : Added I x d g h k ss z r) (pr : Projection x I J t) :
    1+z.inner.length ≤ weight (J.side d).toFinset t g := by
  obtain ⟨_,_,_,_,win,_⟩ := add.install
  have eq := congrArg List.length (win.points pr)
  rw [List.length_map] at eq
  have le := length (J.side d).toFinset (g.lo.evalX t) (g.hi.evalX t)
  unfold weight;omega

theorem extend {w : Word} (chain : ChainAt f h w ss) : HeapSub f h := by
  obtain ⟨_,part,_⟩ := chain.parts
  rw [part.eq]
  exact fun _ _ => TieBookWrapper.rightRead part.sep

structure Running (I J : Inputs) (x : Data) (t : Params) (d : Bool) (r : ℝ) (f : Heap)
    (peak : ℕ) (gs : List SymGap) (s : Bank) (c : ℕ) : Prop where
  room : s.size + 7*mass (J.side d).toFinset t gs ≤ peak
  radius : s.reg (port 37) = .scalar r
  plan : Placed (x.lane d) (x.lane (!d)) t gs
  remaining : ∃ n, c = credit n (mass (J.side d).toFinset t gs) ∧
    ∀ g ∈ gs, Tracks t x d (s.reg (port 35)) (s.reg (port 36)) (g.hi.evalX t) n
  saved : ∃ us ss, cells I d = gs ++ us ∧ ChainAt f s.heap (s.reg (port 0)) ss ∧
    History I x d r f s.heap us ss

variable {s u : Bank} {peak c : ℕ}

theorem Running.same (a : Running I J x t d r f peak gs s c) (stay : Origins.same s u) :
    Running I J x t d r f peak gs u c := by
  constructor
  · rw [stay.size];exact a.room
  · rw [protected_ stay];exact a.radius
  · exact a.plan
  · rw [protected_ stay 35,protected_ stay 36];exact a.remaining
  rw [stay.1,protected_ stay];exact a.saved

theorem Running.inc (a : Running I J x t d r f peak gs s c) : HeapSub f s.heap := by
  obtain ⟨_,_,_,q,_⟩ := a.saved
  exact extend q

end Cell
end DCH.Unified.Merger.DisjointCoreCreate
