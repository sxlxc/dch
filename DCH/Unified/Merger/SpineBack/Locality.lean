module
public import DCH.Unified.Merger.SpineBack.Fringe
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical

open Set Overlay Historical SpliceView DisjointCoreBack

/-- Each stretch in the forward zone is billed by its interior markers and
one boundary. The `edge` constructor charges one unit for an individual
contact, including a cut-entry vertex. -/
inductive Stretches (T : Finset Point) (H : Finset Shortcut) (E : Finset Point) (Z : Set ℝ) :
    List Point → ℕ → Prop
  | empty : Stretches T H E Z [] 0
  | edge {v vs n} (rest : Stretches T H E Z vs n) : Stretches T H E Z (v::vs) (1+n)
  | band {lo hi : ℝ} {vs tail : List Point} {n}
      (zone : Ioo lo hi ⊆ Z) (range : ∀ v ∈ vs, v.1 ∈ Ioo lo hi)
      (clip : ∀ v ∈ vs, v ∈ ClippedChain T H)
      (left : ∃ z ∈ E, z.1 ≤ lo) (right : ∃ z ∈ E, hi ≤ z.1)
      (rest : Stretches T H E Z tail n) :
      Stretches T H E Z (vs ++ tail) (1+markerCount E lo hi+n)

theorem density {T H E Z vs n} (s : Stretches T H E Z vs n)
    (spacing : SpacedOn T H E Z) (ord : vs.Pairwise fun a b => a.1 < b.1) :
    vs.length ≤ 5*n := by
  induction s with
  | empty => simp
  | edge _ ih => have := ih ord.tail;rw [List.length_cons];omega
  | band zone range clip left right _ ih =>
    obtain ⟨a,b,_⟩ := List.pairwise_append.mp ord
    have := marker_density_on spacing _ zone a range clip left right
    have := ih b
    rw [List.length_append];omega

def Covered (x : Data) (w : Window) (τ : Params) (A : Inputs) (d : Bool) (n : ℕ) :=
  ∃ E, SpacedOn (A.side d).toFinset (x.family τ d) E
    (forwardZone (A.side (!d)).toFinset (A.side d).toFinset (x.family τ d)) ∧
    Stretches (A.side d).toFinset (x.family τ d) E
      (forwardZone (A.side (!d)).toFinset (A.side d).toFinset (x.family τ d))
      ((w.clipped d).map (Loc.eval τ)) n

structure Locality (x : Data) (w : Window) (I J : Inputs) (G : Finset Point)
    (L : List Point) (p : Plan) (scale : ℕ) : Prop where
  west : (w.cuts false).mid.map Loc.addr = p.left.vs.map Loc.addr
  east : (w.cuts true).mid.map Loc.addr = p.right.vs.map Loc.addr
  cover : ∀ᶠ t in levels, ∃ a b, Covered x w t (painted t J G) false a ∧
    Covered x w t (painted t J G) true b ∧
    p.left.vs.length + p.right.vs.length + a + b ≤ scale * (units I J L + w.sites.mid.length)

def localRate (scale : ℕ) := refreshRate * (5*scale+1)

theorem localWork {x w I J G L p scale} {u : Name}
    (a : Locality x w I J G L p scale) (logic : Logical x J G u)
    (path : ∀ d, Track x d (w.clipped d) (w.stop d)) :
    w.work+1 ≤ localRate scale * (units I J L + w.sites.mid.length) := by
  obtain ⟨τ,⟨pa,cert,_⟩,n,m,one,two,le⟩ := (logic.geometry.and a.cover).exists
  have count {d n} (c : Covered x w τ (painted τ J G) d n) : (w.clipped d).length ≤ 5*n := by
    obtain ⟨_,sp,tr⟩ := c
    have ord := upperChain_increasing ((painted τ J G).side d).toFinset
    rw [←pa.legal.side_canonical,←(cert.directions d).source] at ord
    have sub := (List.sublist_append_left (w.clipped d) (w.stop d)).trans (path d).sub
    simpa using density tr sp (ord.sublist (sub.map _))
  have l := congrArg List.length a.west
  have r := congrArg List.length a.east
  simp only [List.length_map] at l r
  rw [localRate,Nat.mul_assoc,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  apply w.linear.trans
  apply Nat.mul_le_mul_left
  have := count one
  have := count two
  unfold Window.visits units at *
  omega

end DCH.Unified.Merger.SpineBack
