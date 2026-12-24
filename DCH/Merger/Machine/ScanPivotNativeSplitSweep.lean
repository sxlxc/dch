module

public import DCH.Merger.Machine.ScanPivotNativeSplitClose
import Mathlib.Tactic

/-! Only failed probes on the edited chain are paid before the handoff. At the handoff the other chain is never scanned. -/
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

namespace Zig.Split
open March Trim
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}
theorem Answer.after (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (cut : J.visible=left++(arc++[x])++y::right) (wire : Wired w.heap t.heap J loc [y])
    (start_ : s.reg 2=.nil) (zero : s.reg 0=.nil)
    (go : (round d).Runs s t 324 s.size) (keep : Stayed s t)
    (tail : Answer d t t.heap loc J arc x skipped) : Answer d s w.heap loc J (arc++[x]) y skipped := by
  obtain ⟨v,run,linked,f,cur⟩ := tail
  have enter : (Comparison.equal 2 0).target s=some true := by simp [Comparison.target,start_,zero]
  have act := Routine.while_step (reg:=0) enter go run
  have size : t.size=s.size := congrArg Finset.card (wire.keys.trans (congrArg _ heap.symm))
  rw [size] at act
  refine ⟨v,act.mono ?_ (by simp),Wired.append st cut wire linked,keep.trans f,?_⟩
  · simp only [work,List.length_append,List.length_singleton]
    omega
  · cases arc <;> exact cur

theorem sweep_runs (walk : Trail J left arc right g P Q y skipped)
    (ordered : Ordered J d (arc++[y]))
    (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (blank : Blank w.heap loc arc) (arg : Zig.Args s loc left P y) (start_ : s.reg 2=.nil)
    (guard_ : Stop J arc P Q barrier) (m : Marker w.heap dir loc barrier) :
    Answer d s w.heap loc J arc y (charged J d (clip barrier skipped)) := by
  induction walk generalizing w s with
  | @stop arc right g P Q y site closed =>
    by_cases side : d=g
    · subst g;exact finish st heap site (.inr closed) blank arg start_ guard_ m
    · exact early st heap site side ordered blank arg start_
  | @skip arc right g P Q x y bad site live reject next ih =>
    by_cases side : d=g
    case neg => exact early st heap site side ordered blank arg start_
    subst g
    by_cases eq : barrier=some x
    · exact finish st heap site (.inl (by simp [eq])) blank arg start_ guard_ m
    obtain ⟨b,f,stay,atB,body_⟩ := active site live st heap arg guard_ m eq
    obtain ⟨u,go,g,same,cand,flag⟩ := discard_exec site reject st (f.trans heap) atB
    obtain ⟨v,run,wired,h,cur⟩ := ih ordered st (same.trans (f.trans heap)) blank cand flag (guard_.skip eq) m
    have enter : (Comparison.equal 2 0).target s=some true := by simp [Comparison.target,start_,arg.zero]
    have act := Routine.while_step (reg:=0) enter (body_ u go) run
    have size : u.size=s.size := congrArg (fun k => k.keys.card) (same.trans f)
    rw [size] at act
    refine ⟨v,act.mono ?_ (by simp),wired,(stay.trans g).trans h,cur⟩
    have part : clip barrier (x::bad)=x::clip barrier bad := by simp [clip,eq]
    have own := site.candidates x (by simp)
    have same_ : charged J d (x::clip barrier bad)=x::charged J d (clip barrier bad) :=
      by simp [charged,own]
    simp only [work,part,same_,List.length_cons]
    omega
  | @exchange arc right g P Q x y bad site live pass stable next ih =>
    by_cases side : d=g
    case neg => exact early st heap site side ordered blank arg start_
    subst g
    obtain ⟨b,f,stay,atB,body_⟩ := active site live st heap arg guard_ m (guard_.next site).2
    obtain ⟨u,go,g,wire,cand,flag⟩ := exchange_exec site pass stable st (f.trans heap) atB
    have empty := wire.blank st site.cut blank
    exact Answer.after st heap site.cut wire start_ arg.zero (body_ u go) (stay.trans g)
      (ih (List.pairwise_append.mp ordered).1 (wire.staged st) rfl (fun _ hx => empty _ (List.mem_append_left _ hx)) cand flag
        (guard_.exchange site) (m.keep st site.visible wire))
  | @advance arc right g P Q x q y bad site live pass wins next ih =>
    by_cases side : d=g
    case neg => exact early st heap site side ordered blank arg start_
    subst g
    by_cases eq : barrier=some x
    · exact finish st heap site (.inl (by simp [eq])) blank arg start_ guard_ m
    obtain ⟨b,f,stay,atB,body_⟩ := active site live st heap arg guard_ m eq
    obtain ⟨u,go,g,wire,cand,flag⟩ := advance_exec site pass wins st (f.trans heap) atB
    have empty := wire.blank st site.cut blank
    exact Answer.after st heap site.cut wire start_ arg.zero (body_ u go) (stay.trans g)
      (ih (List.pairwise_append.mp ordered).1 (wire.staged st) rfl (fun _ hx => empty _ (List.mem_append_left _ hx)) cand flag
        (guard_.advance site) (m.keep st site.visible wire))

end Zig.Split

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
