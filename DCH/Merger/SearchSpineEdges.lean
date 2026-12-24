module

public import DCH.Merger.ReversePatchMargins
public import DCH.Merger.SearchSpinePayload
public import DCH.Merger.SearchRankedTrace
import Mathlib.Tactic

/-! The two retained wings are determined by the old working guards. Each open wing releases precisely its two inner search handles. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

open ReverseJobs ReverseWing

variable {S T V : Finset Point} {H K : Finset Shortcut} {source : CandidateTable V}
  {tab : CandidateTable T} {v : SpliceView} {low high : Point} {read : GuardAccess}
  {was mid : List (HeldSegment S K source)} {m k : HeldSegment S K source}
  {stream : List (SiteBand S T H)} {core out rest : List (HeldSegment S K tab)}
  {time : ℕ} {tip₁ tip₂ : Option Point}
local notation "Block" => HeldSegment S K tab
local notation "Prior" => HeldSegment S K source

inductive LeftEdge (p : Point) : Bool → List Prior → Tape → Prop
  | shut : LeftEdge p false [] []
  | shield {m : Prior} {pre : Tape} {x y : Slot}
      (last : m.b.point=p) (cells : tokens m.cells=pre++[x,y]) : LeftEdge p true [m] pre

inductive RightEdge (p : Point) : Bool → List Prior → Tape → Prop
  | shut : RightEdge p false [] []
  | shield {m : Prior} {post : Tape} {x y : Slot}
      (first : m.a.point=p) (cells : tokens m.cells=[x,y]++post) : RightEdge p true [m] post

theorem LeftEdge.length {d : Bool} (e : LeftEdge low d mid xs) : mid.length=d.toNat := by
  cases e <;> rfl

theorem RightEdge.length {d : Bool} (e : RightEdge high d mid xs) : mid.length=d.toNat := by
  cases e <;> rfl

def Edges (low high : Point) (left right : Bool) (mid : List Prior) (out fresh : Tape) (limit : ℕ) :=
  ∃front inner back pre post, mid=front++(inner++back) ∧
    LeftEdge low left front pre ∧ RightEdge high right back post ∧
    out=pre++(fresh++post) ∧ fresh.length≤limit

theorem Edges.widen {left right : Bool} (e : Edges low high left right mid xs ys n)
    (le : n≤t) : Edges low high left right mid xs ys t := by
  obtain ⟨f,i,b,p,q,s,l,r,h,cost⟩ := e
  exact ⟨f,i,b,p,q,s,l,r,h,cost.trans le⟩

theorem joined (run : JointOutput v read m k out time xs)
    (kl : m.b.point=low) (kr : k.a.point=high) (mid : List Prior) :
    Edges low high true true (m::(mid++[k])) (flat out) xs time := by
  cases run with
  | @join a b c f i j u z start stop' before after head tail lo hi one two first last keepL keepR
      walkL walkR atLeft atRight inside A B left right lower upper front core back side₁ side₂ inner =>
    obtain ⟨pre,l₁,l₂,lc,ls,le⟩ := two_before one side₁ first
    obtain ⟨post,r₁,r₂,rc,rs,re⟩ := two_after two side₂ last
    have mid' : i.origin.1≤z.origin.1 := (congrArg Prod.fst first.symm).trans_le core.order
    have paid := fit (ReverseJobs.join inner ⟨(congrArg Prod.fst first).le,mid'⟩)
    refine ⟨_,mid,_,pre,post,rfl,.shield kl lc,.shield kr rc,?_,?_⟩
    · rw [flat_single]
      change tokens (front.append (core.append back))=_
      simp only [tokens_append,ls,rs,List.append_assoc]
    · simp only [List.length_append]
      omega

theorem edges (ok : Layout was) (part : mid ⊆ was) (width : low.1≤high.1)
    (head : inward v false low=true → ∃m,mid.head?=some m ∧ m.b.point=low)
    (tail : inward v true high=true → ∃m,mid.getLast?=some m ∧ m.a.point=high)
    (run : Output v read low high was tip₁ tip₂ core out time xs) :
    Edges low high (inward v false low) (inward v true high) mid (flat out) xs
      ((flat core).length+time) := by
  cases run with
  | closed core offL offR =>
    rw [offL,offR]
    exact ⟨[],mid,[],[],[],by simp,.shut,.shut,by simp,by omega⟩
  | left core onL offR ml key action =>
    obtain ⟨rem,rfl⟩ := first ok part ml key (head onL)
    obtain ⟨pre,u,z,was,sideEq,cost⟩ := left_records action
    rw [onL,offR]
    refine ⟨_,rem,[],pre,[],by rw [List.append_nil]; rfl,
      .shield key was,.shut,?_,?_⟩
    · simp only [flat_append,sideEq,List.append_nil,List.append_assoc]
    · rw [List.length_append]
      omega
  | right core offL onR mr key action =>
    obtain ⟨rem,rfl⟩ := last ok part mr key (tail onR)
    obtain ⟨post,u,z,was,sideEq,cost⟩ := right_records action
    rw [offL,onR]
    refine ⟨[],rem,_,[],post,rfl,.shut,.shield key was,?_,?_⟩
    · simp only [flat_append,sideEq,List.nil_append,List.append_assoc]
    · rw [List.length_append]
      omega
  | both core onL onR ml mr kl kr front back =>
    obtain ⟨rem,rfl⟩ := both ok part width ml mr kl kr (head onL) (tail onR)
    obtain ⟨pre,l₁,l₂,lc,ls,le⟩ := left_records front
    obtain ⟨post,r₁,r₂,rc,rs,re⟩ := right_records back
    rw [onL,onR]
    refine ⟨_,rem,_,pre,post,rfl,.shield kl lc,.shield kr rc,?_,?_⟩
    · simp only [flat_append,ls,rs,List.append_assoc]
    · simp only [List.length_append]
      omega
  | joined onL onR ml mr kl kr action =>
    obtain ⟨rem,rfl⟩ := both ok part width ml mr kl kr (head onL) (tail onR)
    rw [onL,onR]
    exact (joined action kl kr rem).widen (by omega)

end Spine
end DCH.Merger.ReversePatch
