module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseEntry
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseDisjoint
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Pool
import Mathlib.Tactic

/-! A historical line meets a current vertex at height equality only at a defining tip. -/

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

private theorem boundary (U : Finset Point) (f : Rim.Frame) (b : Tie.Boundary) :
    b.pick f ∈ f.full U := by
  rcases b with ⟨l,r⟩
  cases l <;> cases r <;>
    simp [Tie.Boundary.pick,Tie.Layer.pick,Rim.Frame.full,Rim.Frame.outside,
      Rim.Frame.middle,Rim.Frame.first]

private theorem point_case {A : Finset Point} {p q z : Point} (gp : NoThreeCollinear A)
    (mp : p ∈ A) (mq : q ∈ A) (mz : z ∈ A) (lt : p.1 < q.1)
    (line : z.2 = edgeHeight p q z.1) : z = p ∨ z = q := by
  have on_ : OnLine (joinLine p q) z := by
    unfold OnLine joinLine dual
    unfold edgeHeight at line
    linarith
  have ne : p ≠ q := fun eq => lt.ne (congrArg Prod.fst eq)
  exact ((gp _ _ mp _ mq _ mz (onLine_join_left ..) (onLine_join_right lt.ne) on_).resolve_left ne).imp
    Eq.symm Eq.symm

private theorem project {U : Finset Point} (h : Tie.Horizon) (a : TaggedPoint) (ma : a.pt ∈ U) :
    (Columns.mark (h := h) a).pt ∈ (Tie.guards h).full U := by
  let f := Tie.guards h
  cases a with
  | mk v tag =>
    cases tag with
    | left | right | demoted =>
      exact f.hidden.ext _ (f.outer.ext _ (f.gate.ext _ (f.inner.ext _ ma)))
    | boundary b => exact boundary U f b

private theorem member {U : Finset Point} {τ : Params}
    (C : Tie.Coding ((Tie.guards τ.1).full U)) (code : C.send = Tie.image τ.2)
    (a : TaggedPoint) (ma : a.pt ∈ U) :
    a.eval τ ∈ (Tie.pool ((Tie.guards τ.1).full U)).image C.send := by
  have m : Columns.mark τ.1 a ∈ Tie.pool ((Tie.guards τ.1).full U) :=
    Tie.mem_pool.mpr (project τ.1 a ma)
  rw [Columns.evaluate,←code]
  exact Finset.mem_image_of_mem _ m

set_option maxHeartbeats 180000 in
private theorem via_code (U : Finset Point) (τ : Params)
    (C : Tie.Coding ((Tie.guards τ.1).full U)) (code : C.send = Tie.image τ.2)
    (p q z : TaggedPoint) (mp : p.pt ∈ U) (mq : q.pt ∈ U) (mz : z.pt ∈ U) :
    (p.eval τ).1 < (q.eval τ).1 →
      (z.eval τ).2 = edgeHeight (p.eval τ) (q.eval τ) (z.eval τ).1 →
      z.eval τ = p.eval τ ∨ z.eval τ = q.eval τ := by
  let A := (Tie.pool ((Tie.guards τ.1).full U)).image C.send
  have gp : NoThreeCollinear (A : Set Point) :=
    pool_triples (U:=(Tie.guards τ.1).full U) (t:=τ) C code
  have lp : p.eval τ ∈ A := member (U:=U) (τ:=τ) C code p mp
  have lq : q.eval τ ∈ A := member (U:=U) (τ:=τ) C code q mq
  have lz : z.eval τ ∈ A := member (U:=U) (τ:=τ) C code z mz
  intro lt eq
  exact point_case (A:=A) (p:=p.eval τ) (q:=q.eval τ) (z:=z.eval τ) gp lp lq lz lt eq

set_option maxHeartbeats 180000 in
theorem third (p q z : TaggedPoint) :
    ∀ᶠ τ in levels, (p.eval τ).1 < (q.eval τ).1 →
      (z.eval τ).2 = edgeHeight (p.eval τ) (q.eval τ) (z.eval τ).1 →
      z.eval τ = p.eval τ ∨ z.eval τ = q.eval τ := by
  let U : Finset Point := {p.pt,q.pt,z.pt}
  filter_upwards [supported U] with τ hyp
  obtain ⟨_,C,code⟩ := hyp
  have mp : p.pt ∈ U := by simp [U]
  have mq : q.pt ∈ U := by simp [U]
  have mz : z.pt ∈ U := by simp [U]
  exact via_code U τ C code p q z mp mq mz

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Seek
