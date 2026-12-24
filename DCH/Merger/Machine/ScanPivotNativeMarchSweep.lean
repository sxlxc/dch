module

public import DCH.Merger.Machine.ScanPivotNativeMarchPass
import Mathlib.Tactic

/-! Realize the entire certified comparison path as a pointer-machine loop. Each iteration has constant cost and the heap is unchanged. -/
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

def sweep (d : Bool) : Routine 10 9 := .repeatWhile (.equal 2 0) 0 (body d)
def work (d : Bool) (k : ℕ) := k*(bodyCost d+2)+1

theorem sweep_runs {out : Option Point} {k : ℕ}
    (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (base : ∀z∈edge,z∈J.points) (spine : PacketSpine w.heap J d loc L)
    (path : Path J edge P y out k) (prefix_ : ∃tail,L=P++tail)
    (entry : Entry s loc L edge P y) :
    ∃t,(sweep d).Runs s t (work d k) s.size ∧ Held s t ∧ t.reg 4=Publish.encode loc out := by
  induction path generalizing s with
  | empty =>
    have halt : (Comparison.equal 2 0).target s=some false := by
      simp [Comparison.target,entry.nil_,entry.flag]
    exact ⟨s,(Routine.while_done halt).mono (by simp [work]) le_rfl,⟨rfl,rfl,rfl,rfl⟩,entry.cand⟩
  | @discard P x y out k mem bad tail ih =>
    obtain ⟨u,run,f,next⟩ := entry.discard st heap base mem spine prefix_ bad
    obtain ⟨ys,eq⟩ := prefix_
    obtain ⟨t,go,g,out⟩ := ih (f.heap.trans heap) ⟨x::ys,by simpa using eq⟩ next
    have act := Routine.while_step (reg:=0) entry.enter run go
    rw [f.size] at act
    refine ⟨t,act.mono ?_ (by simp),f.trans g,out⟩
    simp only [work,add_mul,one_mul]
    omega
  | @advance P x y q out k mem check prev wins tail ih =>
    obtain ⟨u,run,f,last,ready,cur⟩ := entry.check st heap base mem spine prefix_ check prev
    have move : Move x y (some q) := ⟨q,rfl,wins⟩
    have next : Entry u loc L edge (P++[x]) q :=
      ⟨f.nil_.trans entry.nil_,f.base.trans entry.base,f.first.trans entry.first,cur move,
        by simp [tip,last,Publish.encode],by simp [ready,move]⟩
    obtain ⟨t,go,g,out⟩ := ih (f.heap.trans heap) prefix_ next
    have act := Routine.while_step (reg:=0) entry.enter run go
    rw [f.size] at act
    refine ⟨t,act.mono ?_ (by simp),f.trans g,out⟩
    simp only [work,add_mul,one_mul]
    omega
  | found mem check prev lose =>
    obtain ⟨t,run,f,last,ready,_⟩ := entry.check st heap base mem spine prefix_ check prev
    have halt : (Comparison.equal 2 0).target t=some false := by
      simp [Comparison.target,f.nil_,entry.nil_,ready,lose]
    have act := Routine.while_step (reg:=0) entry.enter run (Routine.while_done halt)
    rw [f.size] at act
    exact ⟨t,act.mono (by simp [work]) (by simp),f,last⟩

theorem price (d : Bool) : bodyCost d+2 ≤ 250 := by cases d <;> decide +kernel

theorem find_runs (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (dis : exclusive J) (cut : J.visible=left++mid++arc++y::right)
    (spine : PacketSpine w.heap J d loc L) (src : ∀q∈L,q∈J.side d)
    (ord : L.Pairwise fun u v => u.1<v.1) (sub : mid⊆L)
    (across : y∈J.side (!d)) (same : ∀q∈arc,q∈J.side (!d))
    (entry : Entry s loc L left.getLast? L y) :
    ∃t,(sweep d).Runs s t (2+250*L.length+250*arc.length) s.size ∧ Held s t ∧
      t.reg 4=Publish.encode loc (left++mid).getLast? := by
  obtain ⟨k,le,path⟩ := solve st dis cut src ord sub across same
  have base : ∀z∈left.getLast?,z∈J.points := by
    intro z hz
    have mem : z∈J.visible := cut ▸ List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_of_mem_getLast? hz)))
    exact upperVertices_subset _ (mem_upperChain.mp mem)
  obtain ⟨t,act,f,out⟩ := sweep_runs st heap base spine path ⟨[],by simp⟩ entry
  refine ⟨t,act.mono ?_ le_rfl,f,out⟩
  have bound := Nat.mul_le_mul le (price d)
  unfold work
  omega

end March

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
