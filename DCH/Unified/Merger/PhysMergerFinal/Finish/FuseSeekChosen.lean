module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseSeekRouted
import Mathlib.Tactic

/-! The deterministic probe chooses a single locator across all sufficiently fine perturbations. -/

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

theorem chosen (st : Chord.State x root h) (mask : Compressed x h g)
    (a : ProbeFacts x A τ d) (witness : EndRows x (!d) g e)
    (edge : SiteEnd (A.side (!d)).toFinset (A.side d).toFinset (x.family τ d))
    (held : e.matches τ high edge) (east : Bool)
    (point : pt = if high then edge.toLeft else edge.toRight)
    (span : ∃ p ∈ (A.side d).toFinset, ∃ q ∈ (A.side d).toFinset, p.1 < pt.1 ∧ pt.1 < q.1) :
    Chosen x A τ d east g e pt.1 := by
  cases edge with
  | equality q =>
    have eq : pt = q.point := by simpa [SiteEnd.toLeft,SiteEnd.toRight] using point
    rw [eq]
    exact equality st mask a witness q held east
  | selected c =>
    have eq : pt = facing c high := point
    rw [eq] at span ⊢
    obtain ⟨kind,_,ray,cur,adj,org,exit_⟩ := held
    have origin : (Anchors.endpoint high ray.a ray.b).eval τ = c.origin := by
      cases high <;> exact org
    exact routed st mask a witness kind cur adj (on_ray adj origin).1 (clipped c high)
      span exit_ east

private theorem deterministic {u v : Word}
    (one : Found g east i u) (two : Found g east i v) : u = v := by
  let s : Mem := ⟨fun _ => .ptr i,g⟩
  obtain ⟨t₁,o,_,first_⟩ := probe_runs (s:=s) one rfl
  obtain ⟨t₂,p,_,last_⟩ := probe_runs (s:=s) two rfl
  obtain ⟨_,eq,c₁,_⟩ := o.call
  obtain ⟨_,other,c₂,_⟩ := p.call
  have same : t₁ = t₂ := eq.symm.trans
    ((congrArg (probe east).memory (c₁.unique c₂).1).trans other)
  rw [←first_,same,last_]

theorem unique (nd : (vs.map Loc.addr).Nodup)
    (one : Found g east i (token ll)) (two : Found g east i (token rr))
    (live : ∀ v ∈ ll, v ∈ vs) (more : ∀ v ∈ rr, v ∈ vs) : ll = rr := by
  have eq := deterministic one two
  cases ll <;> cases rr <;> try first | rfl | contradiction
  exact congrArg some (List.inj_on_of_nodup_map nd (live _ rfl) (more _ rfl) (Word.ptr.inj eq))

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Seek
