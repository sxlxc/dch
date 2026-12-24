module

public import DCH.Merger.Machine.ScanPivotNativeReboundFinish
import Mathlib.Tactic

/-! For arbitrary replacements the modified search still satisfies the original trim ledger, with a larger absolute constant. -/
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

namespace Zig.Rebound
open March Memo Trim Glide Region Anchor Relay
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}
theorem Answer.after (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (cut : J.visible=left++(arc++[x])++y::right) (wire : Wired w.heap t.heap J loc [y])
    (start_ : s.reg 2=.nil) (zero : s.reg 0=.nil)
    (go : (round d).Runs s t 428 s.size) (keep : Stayed s t)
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
    (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (blank : Blank w.heap loc arc) (arg : Zig.Args s loc left P y) (start_ : s.reg 2=.nil)
    (guard_ : Stop J arc P Q barrier) (m : Marker w.heap dir loc barrier) :
    Answer d s w.heap loc J arc y (clip barrier skipped) := by
  induction walk generalizing w s with
  | stop site closed => exact finish site st heap blank arg start_ guard_ m (.inr closed)
  | @skip arc right g P Q x y bad site live reject next ih =>
    by_cases eq : barrier=some x
    · exact finish site st heap blank arg start_ guard_ m (.inl (by simp [eq]))
    by_cases on : Enabled J d g left (P++[x]) Q barrier
    · exact accepted site st heap blank arg start_ guard_ m on
    obtain ⟨b,f,stay,atB,body_⟩ := active site live st heap arg guard_ m eq on
    obtain ⟨u,go,g,same,cand,flag⟩ := discard_exec site reject st (f.trans heap) atB
    obtain ⟨v,run,wired,h,cur⟩ := ih st (same.trans (f.trans heap)) blank cand flag (guard_.skip eq) m
    have enter : (Comparison.equal 2 0).target s=some true := by simp [Comparison.target,start_,arg.zero]
    have act := Routine.while_step (reg:=0) enter (body_ u go) run
    have size : u.size=s.size := congrArg (fun k => k.keys.card) (same.trans f)
    rw [size] at act
    refine ⟨v,act.mono ?_ (by simp),wired,(stay.trans g).trans h,cur⟩
    have part : clip barrier (x::bad)=x::clip barrier bad := by simp [clip,eq]
    simp only [work,part,List.length_cons]
    omega
  | @exchange arc right g P Q x y bad site live pass stable next ih =>
    by_cases on : Enabled J d g left (P++[x]) Q barrier
    · exact accepted site st heap blank arg start_ guard_ m on
    obtain ⟨b,f,stay,atB,body_⟩ := active site live st heap arg guard_ m (guard_.next site).2 on
    obtain ⟨u,go,g,wire,cand,flag⟩ := exchange_exec site pass stable st (f.trans heap) atB
    have empty := wire.blank st site.cut blank
    exact Answer.after st heap site.cut wire start_ arg.zero (body_ u go) (stay.trans g)
      (ih (wire.staged st) rfl (fun _ hx => empty _ (List.mem_append_left _ hx)) cand flag
        (guard_.exchange site) (m.keep st site.visible wire))
  | @advance arc right g P Q x q y bad site live pass wins next ih =>
    by_cases eq : barrier=some x
    · exact finish site st heap blank arg start_ guard_ m (.inl (by simp [eq]))
    by_cases on : Enabled J d g left (P++[x]) (Q++[q]) barrier
    · exact accepted site st heap blank arg start_ guard_ m on
    obtain ⟨b,f,stay,atB,body_⟩ := active site live st heap arg guard_ m eq on
    obtain ⟨u,go,g,wire,cand,flag⟩ := advance_exec site pass wins st (f.trans heap) atB
    have empty := wire.blank st site.cut blank
    exact Answer.after st heap site.cut wire start_ arg.zero (body_ u go) (stay.trans g)
      (ih (wire.staged st) rfl (fun _ hx => empty _ (List.mem_append_left _ hx)) cand flag
        (guard_.advance site) (m.keep st site.visible wire))

end Zig.Rebound

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
