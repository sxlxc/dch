module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseSeekOrdinary
import Mathlib.Tactic

/-! Resolve the stored exit of a selected point at a surviving edge or a historical cut. -/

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

private theorem wall (a : ProbeFacts x A τ d)
    (extreme : (x.lane d).head? = some v ∨ (x.lane d).getLast? = some v)
    (span : ∃ p ∈ (A.side d).toFinset, ∃ q ∈ (A.side d).toFinset,
      p.1 < (v.eval τ).1 ∧ (v.eval τ).1 < q.1) : False := by
  obtain ⟨p,mp,q,mq,lo,hi⟩ := span
  rw [List.mem_toFinset,←(a.cert.directions d).source] at mp mq
  obtain ⟨l,ml,rfl⟩ := List.mem_map.mp mp
  obtain ⟨r,mr,rfl⟩ := List.mem_map.mp mq
  have ord := a.ordered
  rcases extreme with first_|last_
  · cases eq : x.lane d with
    | nil => simp [eq] at first_
    | cons u us =>
      rw [eq] at ord ml first_
      obtain rfl := Option.some.inj first_
      rcases List.mem_cons.mp ml with rfl|m
      · exact lo.false
      exact lo.not_ge ((List.pairwise_cons.mp ord).1 _ m).le
  cases eq : x.lane d using List.reverseRecOn with
  | nil => simp [eq] at last_
  | append_singleton us u =>
    rw [eq] at ord mr last_
    have eq' : u = v := by simpa using last_
    subst v
    rcases List.mem_append.mp mr with m|m
    · exact hi.not_ge ((List.pairwise_append.mp ord).2.2 r m u List.mem_cons_self).le
    obtain rfl := List.mem_singleton.mp m
    exact hi.false

theorem routed (st : Chord.State x root h) (mask : Compressed x h g)
    (a : ProbeFacts x A τ d) (witness : EndRows x (!d) g e)
    (kind : e.kind = .established) (cur : ray ∈ e.line)
    (edge : Adjacent (upperVertices (A.side (!d)).toFinset) (ray.a.eval τ) (ray.b.eval τ))
    (touch : pt.2 = edgeHeight (ray.a.eval τ) (ray.b.eval τ) pt.1)
    (clip : pt ∈ clippedRegion (upperClosure (A.side d).toFinset) (x.family τ d))
    (span : ∃ p ∈ (A.side d).toFinset, ∃ q ∈ (A.side d).toFinset, p.1 < pt.1 ∧ pt.1 < q.1)
    (exit_ : ray.exitAt τ pt) (east : Bool) :
    Chosen x A τ d east g e pt.1 := by
  have ref := witness.ref.resolve_left (fun h => by cases kind.symm.trans h.2.1)
  obtain ⟨v,left,hit⟩ := ref.2.2 _ cur
  rw [Bool.not_not] at hit
  generalize right : ray.hitB = b at hit
  generalize route : ray.route = k at hit
  cases hit with
  | wall extreme =>
    obtain ⟨u,hu,test⟩ := exit_
    obtain rfl := Option.some.inj (left.symm.trans hu)
    rw [right] at test
    have col : pt.1 = (v.eval τ).1 := test.1
    rw [col] at span
    exact (wall a extreme span).elim
  | @cut c mc =>
    let w : Shortcut := ⟨c.left.eval τ,c.right.eval τ,(a.cert.directions d).valid c mc⟩
    have meet : pt.2 = w.height pt.1 := meet_on exit_ left right w.ordered
    have cover : pt.1 ∈ w.extent (upperClosure (A.side d).toFinset) := by
      change (pt.1,w.height pt.1) ∈ upperClosure (A.side d).toFinset
      rw [←meet,Prod.mk.eta]
      exact (mem_clippedRegion.mp clip).1
    exact guard_choice st mask a mc rfl cover witness kind cur route east
  | @edge _ v₂ adj =>
    have raw := DisjointCoreCreate.Bridge.Consecutive.eval (p:=v) (q:=v₂) adj
      ((a.cert.directions d).source.trans (a.legal.side_canonical d))
    have meet := meet_on (a:=v) (b:=v₂) exit_ left right raw.2.2.1
    have ml : v ∈ x.lane d := adj.mem.1
    have mr : v₂ ∈ x.lane d := adj.mem.2
    apply ordinary st mask a ml mr raw meet (mem_clippedRegion.mp clip).1
      (fun mem => avoids a.gp a.dis edge mem touch) (a.exclusive ml mr raw edge touch meet clip)
    obtain ⟨_,rd,field⟩ := witness.bound
    obtain ⟨_,lk,data⟩ := witness.line _ cur
    change e.line = some ray at cur
    refine .edge (j:=ray.addr) ⟨_,rd,(field 0 (by decide)).trans ?_⟩
      ⟨_,rd,(field 2 (by decide)).trans ?_⟩ ⟨_,lk,(data 4 (by decide)).trans ?_⟩
      ⟨_,lk,(data (exitField east) (by cases east <;> decide)).trans ?_⟩
    · change Word.scalar e.kind.code = _
      rw [kind]
      rfl
    · change optPtr (e.line.map Line.addr) = _
      rw [cur]
      rfl
    · change optPtr ray.route = _
      rw [route]
      rfl
    cases east
    · change optPtr (ray.hitA.map Loc.cache) = _
      rw [left]
      rfl
    change optPtr (ray.hitB.map Loc.cache) = _
    rw [right]
    rfl

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Seek
