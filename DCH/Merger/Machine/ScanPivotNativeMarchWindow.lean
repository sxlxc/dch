module

public import DCH.Merger.Machine.ScanPivotNativeMarchInit
import Mathlib.Tactic

/-! A report may start with any surviving subsequence of the insertion packet and switch to a homogeneous suffix. The outer endpoint and ownership test separate the mixed case from a single tangent walk. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}
variable {w : Memory}
local notation "pivot" => locate es old.point


namespace Compact
open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)

namespace March
variable {x y z q : Point} {edge prior : Option Point} {P mid seen : List Point} {t : Local}

def Allowed (I J : Inputs) (p : Point) (L : List Point) : Prop :=
  ∀left right,I.visible=left++p::right → ∃mid arc g,I.report J=mid++arc ∧ mid⊆L ∧
    ∀q∈arc++right.head?.toList,q∈J.side g

theorem clipped (legal : LegalReplace I d p L) (ok : Clip.Allowed I target_ p L) :
    Allowed I target_ p L := by
  intro left right cut
  obtain ⟨mid,arc,g,report,shape,one⟩ := Clip.window legal ok cut
  exact ⟨mid,arc,g,report,shape.elim (fun eq => eq ▸ List.Subset.refl _) And.right,one⟩

theorem simple (ok : Tangent.Run I J p) : Allowed I J p L := by
  intro left right cut
  obtain ⟨g,one⟩ := ok _ _ cut
  exact ⟨[],I.report J,g,rfl,by simp,one⟩

theorem empty_packet (_ : LegalReplace I d p []) (ok : Allowed I (I.replace d p []) p []) :
    Tangent.Run I (I.replace d p []) p := by
  intro left right cut
  obtain ⟨mid,arc,g,report,sub,one⟩ := ok left right cut
  have eq : mid=[] := by simpa using sub
  exact ⟨g,by simpa [report,eq] using one⟩

variable {R : List Point}

def Mixed (J : Inputs) (d : Bool) (L left right R : List Point) : Prop :=
  ∃mid arc y tail rest,R=mid++arc ∧ mid⊆L ∧ (∀q∈arc++right.head?.toList,q∈J.side (!d)) ∧
    far J right=some y ∧ J.visible=left++mid++tail++y::rest ∧ tail.length≤arc.length ∧
    y∈J.side (!d) ∧ ∀q∈tail,q∈J.side (!d)

theorem out_edge (cut : J.visible=left++R++right)
    (ne : R++right.head?.toList≠[]) :
    ∃y,far J right=some y ∧ y∈R++right.head?.toList ∧ left.getLast?≠some y := by
  cases right with
  | nil =>
    cases R using List.reverseRecOn with
    | nil => simp at ne
    | append_singleton R y =>
      refine ⟨y,by simp [far,cut],by simp,?_⟩
      have order := upperChain_increasing J.points
      change List.Pairwise _ J.visible at order
      rw [cut,List.append_nil] at order
      exact fun bad => lt_irrefl _ ((List.pairwise_append.mp order).2.2 _ (List.mem_of_getLast? bad) _ (by simp))
  | cons y ys =>
    refine ⟨y,rfl,by simp,?_⟩
    have order := upperChain_increasing J.points
    change List.Pairwise _ J.visible at order
    rw [cut] at order
    exact fun bad => lt_irrefl _ ((List.pairwise_append.mp order).2.2 _
      (List.mem_append_left _ (List.mem_of_getLast? bad)) _ List.mem_cons_self)

theorem route (a : Prepared s t loc J L left right d)
    (cut : J.visible=left++R++right) (src : ∀q∈L,q∈J.side d) (dis : exclusive J)
    (ok : ∃mid arc g,R=mid++arc ∧ mid⊆L ∧ ∀q∈arc++right.head?.toList,q∈J.side g) :
    (t.reg 2=.nil ∧ Mixed J d L left right R) ∨
      (t.reg 2≠.nil ∧ ∃g,∀q∈R++right.head?.toList,q∈J.side g) := by
  obtain ⟨mid,arc,g,rfl,sub,one⟩ := ok
  have all_ (same : g=d ∨ arc++right.head?.toList=[]) : ∀q∈mid++arc++right.head?.toList,q∈J.side d := by
    intro q hq
    rw [List.append_assoc] at hq
    rcases List.mem_append.mp hq with m|m
    · exact src q (sub m)
    · rcases same with rfl|empty
      · exact one _ m
      · simp [empty] at m
  by_cases same : g=d ∨ arc++right.head?.toList=[]
  · refine .inr ⟨?_,d,all_ same⟩
    intro flag
    obtain ⟨y,edge,ne,miss⟩ := a.switch_.mp flag
    by_cases empty : mid++arc++right.head?.toList=[]
    · cases right with
      | nil =>
        have eq : mid++arc=[] := by simpa only [List.head?_nil,Option.toList_none,List.append_nil] using empty
        exact ne (by simpa [far,cut,eq] using edge)
      | cons => simp at empty
    obtain ⟨z,hit,mem,_⟩ := out_edge cut empty
    exact miss (Option.some.inj (hit.symm.trans edge) ▸ all_ same _ mem)
  have opp : g=(!d) := by cases g <;> cases d <;> simp_all
  have nonempty : arc++right.head?.toList≠[] := fun h => same (.inr h)
  subst g
  have cut' : J.visible=(left++mid)++arc++right := by simpa using cut
  obtain ⟨y,edge,hit,_⟩ := out_edge cut' nonempty
  have ne : mid++arc++right.head?.toList≠[] := by simp [List.append_assoc,nonempty]
  obtain ⟨z,edge',_,older⟩ := out_edge cut ne
  have eq := Option.some.inj (edge'.symm.trans edge)
  subst z
  have across := one y hit
  refine .inl ⟨a.switch_.mpr ⟨y,edge,older,fun m => distinct dis m across rfl⟩,mid,arc,y,?_⟩
  cases right with
  | nil =>
    cases arc using List.reverseRecOn with
    | nil => simp at nonempty
    | append_singleton ys z =>
      have eq : z=y := by simpa [far,cut'] using edge
      subst z
      exact ⟨ys,[],rfl,sub,one,edge,by simpa using cut',by simp,across,
        fun q hq => one q (List.mem_append_left _ (List.mem_append_left _ hq))⟩
  | cons z zs =>
    have eq : z=y := Option.some.inj edge
    subst z
    exact ⟨arc,zs,rfl,sub,one,edge,cut',le_rfl,across,fun q hq => one q (List.mem_append_left _ hq)⟩

end March

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
