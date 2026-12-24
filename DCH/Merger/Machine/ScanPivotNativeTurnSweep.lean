module

public import DCH.Merger.Machine.ScanPivotNativeTurnFinish
import Mathlib.Tactic

/-! Execute the initial opposing pass, transfer the upper-hull witness at the first crossing and finish the bounded sweep. -/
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

namespace Zig.Turn
open March Memo Trim
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point}

theorem Answer.after (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (cut : J.visible=left++(arc++[x])++y::right) (wire : Wired w.heap t.heap J loc [y])
    (start_ : s.reg 2=.nil) (zero : s.reg 0=.nil)
    (go : (body d).Runs s t 343 s.size) (keep : Stayed s t)
    (tail : Answer t t.heap loc J d arc x j skipped) : Answer s w.heap loc J d (arc++[x]) y j skipped := by
  obtain ⟨v,run,linked,f,cur⟩ := tail
  have enter : (Comparison.equal 2 0).target s=some true := by simp [Comparison.target,start_,zero]
  have act := Routine.while_step (reg:=0) enter go run
  have size : t.size=s.size := congrArg Finset.card (wire.keys.trans (congrArg _ heap.symm))
  rw [size] at act
  refine ⟨v,act.mono ?_ (by simp),Wired.append st cut wire linked,keep.trans f,?_⟩
  · simp only [fee,List.length_append,List.length_singleton]
    omega
  · cases arc <;> exact cur

theorem Road.runs (walk : Road J left b arc right d P Q y j skipped)
    (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (blank : Blank w.heap loc arc) (arg : Zig.Args s loc left P y) (start_ : s.reg 2=.nil)
    (guard_ : Stop J arc P Q barrier) (m : Marker w.heap dir loc barrier)
    (edit : ∀z∈barrier,z∈J.side d) (low : left.getLast?=some b) :
    Answer s w.heap loc J d arc y j (clip barrier skipped) := by
  induction walk generalizing w s with
  | stop site closed => exact finish st heap site (.inr closed) blank arg start_ guard_ m
  | @skip arc right d P Q x y j bad site live reject next ih =>
    by_cases eq : barrier=some x
    · exact finish st heap site (.inl (by simp [eq])) blank arg start_ guard_ m
    obtain ⟨u,f,stay,atB,body_⟩ := Trim.active site live st heap arg guard_ m eq
    obtain ⟨v,go,g,same,cand,flag⟩ := discard_exec site reject st (f.trans heap) atB
    have before := same.trans f
    obtain ⟨c,step,kept,k,here,start⟩ := live_body st (before.trans heap) next.site (body_ v go) cand flag
    have age := kept.trans before
    obtain ⟨t,run,wired,h,cur⟩ := ih st (age.trans heap) blank here start (guard_.skip eq) m edit
    have enter : (Comparison.equal 2 0).target s=some true := by simp [Comparison.target,start_,arg.zero]
    have act := Routine.while_step (reg:=0) enter step run
    have size : c.size=s.size := congrArg (fun h => h.keys.card) age
    rw [size] at act
    refine ⟨t,act.mono ?_ (by simp),wired,((stay.trans g).trans k).trans h,cur⟩
    have part : clip barrier (x::bad)=x::clip barrier bad := by simp [clip,eq]
    simp only [fee,part,List.length_cons]
    omega
  | @advance arc right d P Q x q y j bad site live pass wins next ih =>
    by_cases eq : barrier=some x
    · exact finish st heap site (.inl (by simp [eq])) blank arg start_ guard_ m
    obtain ⟨u,f,stay,atB,body_⟩ := Trim.active site live st heap arg guard_ m eq
    obtain ⟨v,go,g,wire,cand,flag⟩ := advance_exec site pass wins st (f.trans heap) atB
    obtain ⟨c,step,kept,k,here,start⟩ := live_body (wire.staged st) rfl next.site (body_ v go) cand flag
    have linked : Wired w.heap c.heap J loc [y] := kept ▸ wire
    have empty := linked.blank st site.cut blank
    exact Answer.after st heap site.cut linked start_ arg.zero step ((stay.trans g).trans k)
      (ih (linked.staged st) rfl (fun _ hx => empty _ (List.mem_append_left _ hx)) here start
        (guard_.advance site) (m.keep st site.visible linked) edit)
  | @exchange arc right d P Q x y j bad site live pass stable R path cap next =>
    obtain ⟨u,f,stay,atB,body_⟩ := Trim.active site live st heap arg guard_ m (guard_.next site).2
    obtain ⟨v,go,g,wire,cand,flag⟩ := exchange_exec site pass stable st (f.trans heap) atB
    have empty := wire.blank st site.cut blank
    obtain ⟨t,step,linked,k,cur,halt⟩ := crossed_body site path next (wire.staged st) rfl (body_ v go)
      (fun _ hx => empty _ (List.mem_append_left _ hx)) cand flag (swapped edit guard_ site)
      (m.keep st site.visible wire) low
    have keep := (stay.trans g).trans k
    have enter : (Comparison.equal 2 0).target s=some true := by simp [Comparison.target,start_,arg.zero]
    have end_ : (Comparison.equal 2 0).target t=some false := by simp [Comparison.target,keep.nil_,arg.zero,halt]
    have act := Routine.while_step (reg:=0) enter step (Routine.while_done end_)
    have size := step.output_size
    refine ⟨t,act.mono ?_ (by simpa using size),Wired.append st site.cut wire linked,keep,?_⟩
    · simp only [fee,List.length_append,List.length_singleton]
      omega
    · cases arc <;> exact cur

end Zig.Turn

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
