module

public import DCH.Merger.Machine.ScanPivotNativeHotTrace
import Mathlib.Tactic

/-! Transfer each hidden sibling below the retired contact to the existing right contact. No first-in-run hypothesis is used. -/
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

namespace Zig.Hot
open March Memo Trim Region Glide Turn Phase Bypass Fence
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

namespace Site

variable (e : Site I d p L left right y f)
include e

theorem pair : Band I d p y := by
  intro a barrier
  constructor
  · exact fun lt => lt.trans e.next.2.2.1
  · intro lt
    have le := le_of_not_gt (fun gt => lt.not_ge
      (e.next.2.2.2 _ (mem_upperChain.mp barrier.2) gt))
    exact le.lt_of_ne (fun eq => e.away ((upperVertex_x_injective
      (mem_upperChain.mp barrier.2) e.next.1 eq) ▸ barrier.1))

theorem public_ (vis : Public I d u) (ne : u≠p) : Public target_ d u :=
  ⟨keep_side vis.1 ne,e.legal.survivors vis.2 ne⟩

theorem band (near : Band I d u z) : Band target_ d u z :=
  fun a h => near a ⟨by rw [←Solo.other_after I d p L];exact h.1,e.keep h.2⟩

theorem later (old : Law I f) (own : x∈I.side (!d)) (cap : Ceiling (I.side (!d)) p (some x)) :
    ∃q∈prior f y,x.1≤q.1 := by
  obtain ⟨q,hit,le⟩ := e.active
  obtain ⟨g,side,self|contact⟩ :=
    old.cap _ (upperVertices_subset _ (mem_upperChain.mp e.before.2)) _ hit le
  · have same : g=(!d) := by rw [←unique_owner e.off side e.high];simp
    subst g
    exact False.elim ((cap.1.trans e.next.2.2.1).not_ge
      (self.2 x (subset_upperClosure _ (List.mem_toFinset.mpr own))))
  · have same : g=(!d) := by rw [←unique_owner e.off side e.high];simp
    subst g
    have link : f y=some q := hit
    have bound := contact.2
    have ⟨low,strong⟩ := move_lower own cap e.legal.exposed e.before.2 e.next.2.2.1
    refine ⟨q,by simp [prior,link,Option.filter,bound.1],le_of_not_gt ?_⟩
    intro lt
    exact (strong _ contact.1 lt).not_ge ((dual_le_left low.below _).mp
      (bound.2 x (subset_upperClosure _ (List.mem_toFinset.mpr own))))

theorem persistent (old : Law I f) (mark : Inside I d z) : Inside target_ d z := by
  obtain ⟨u,x,vis,near,own,cap,lt⟩ := mark
  by_cases ne : u=p
  · subst u
    obtain ⟨q,hit,le⟩ := e.later old own cap
    obtain ⟨live,base⟩ := held e.off old e.high hit
    exact ⟨y,q,e.public_ e.before e.stay,e.band (e.pair.symm.trans near),
      by rw [Solo.other_after];exact live,base.keep e.legal,lt.trans_le le⟩
  · exact ⟨u,x,e.public_ vis ne,e.band near,by rw [Solo.other_after];exact own,
      cap.keep e.legal,lt⟩

theorem guard (h : Guard I d u) (ne : u≠p) : Guard target_ d u := by
  refine ⟨e.public_ h.1 ne,?_⟩
  rintro ⟨a,b,ma,mb,ab,bu,ga,gb⟩
  exact h.2 ⟨a,b,⟨Tie.existed e.legal (e.keep ma.2) ma.1,e.keep ma.2⟩,
    ⟨Tie.existed e.legal (e.keep mb.2) mb.1,e.keep mb.2⟩,ab,bu,
    ga.was e.legal e.away,gb.was e.legal e.away⟩

theorem transfer (h : Guard I d p) : Guard target_ d y := by
  refine ⟨e.public_ e.before e.stay,?_⟩
  rintro ⟨a,b,ma,mb,ab,bu,ga,gb⟩
  have inB : Public I d b := ⟨Tie.existed e.legal (e.keep mb.2) mb.1,e.keep mb.2⟩
  have bp : b.1<p.1 := by
    have le := le_of_not_gt (fun gt => bu.not_ge (e.next.2.2.2 _ (mem_upperChain.mp inB.2) gt))
    exact le.lt_of_ne (fun eq => Tie.erased e.ok e.legal e.gone ((inB.same h.1 eq) ▸ mb.1))
  exact h.2 ⟨a,b,⟨Tie.existed e.legal (e.keep ma.2) ma.1,e.keep ma.2⟩,inB,ab,bp,
    (ga.was e.legal e.away).trans e.pair.symm,(gb.was e.legal e.away).trans e.pair.symm⟩

end Site

end Zig.Hot

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
