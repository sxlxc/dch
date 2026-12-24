module

public import DCH.Merger.Machine.ScanPivotNativeHostEdge
import Mathlib.Tactic

/-! The finite sweep follows the linked report until its coded right guard. The only additional edge processed is the right guard. -/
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

namespace Zig.Port.Host
open March Trim
open Glide (follow follow_start)
variable {lo hi : Point}
variable {tick : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

variable {name : Point → ℕ} {stop : ℕ}

theorem walk_runs (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (cut : J.visible=left++arc++right) (zero : s.reg 0=.nil)
    (cur : s.reg 1=Publish.encode loc left.getLast?)
    (high : s.reg 5=Publish.encode loc right.head?)
    (end_ : s.reg 7=.ptr stop) (slot : s.reg 6=nextAt (arc.map name) (.ptr stop)) (stream : Stream s.heap name loc stop arc) :
    ∃v t,walk.Runs s v (23*arc.length+1) s.size ∧
      finish.Runs v t 17 s.size ∧ Wired w.heap t.heap J loc (arc++right.head?.toList) ∧ saved s t := by
  induction arc generalizing left s w with
  | nil =>
    have test : (Comparison.equal 6 7).target s=some true := by simp [Comparison.target,slot,end_,nextAt]
    obtain ⟨t,act,wire,frame⟩ := finish_runs st heap (by simpa using cut) zero cur high
    exact ⟨s,t,Routine.until_done test,act,wire,frame⟩
  | cons x arc ih =>
    have full : J.visible=left++x::(arc++right) := by simpa using cut
    obtain ⟨neq,pair,hop,tail⟩ := stream
    obtain ⟨t,act,wire,keep,at_,past⟩ := round_runs st heap full zero cur slot pair hop
    have after_ : J.visible=(left++[x])++arc++right := by simpa using cut
    have updated : Stream t.heap name loc stop arc := by
      apply tail.frame
      intro i f hf
      rw [heap]
      exact wire.frame _ _ (.inl (by fin_cases f <;> first | decide | simp at hf))
    obtain ⟨v,u,rest,done_,now,safe⟩ := ih (s:=t) (wire.staged st) rfl after_
      ((keep 0 (by decide)).trans zero) (by simpa [Publish.encode] using at_)
      ((keep 5 (by decide)).trans high) ((keep 7 (by decide)).trans end_) past updated
    have go : (Comparison.equal 6 7).target s=some false := by simp [Comparison.target,slot,end_,nextAt,neq]
    have sz : t.size=s.size := congrArg Finset.card (wire.keys.trans (congrArg _ heap.symm))
    refine ⟨v,u,(Routine.until_step go act rest).mono ?_ (by simp [sz]),sz ▸ done_,
      ⟨now.keys.trans wire.keys,?_,?_⟩,fun j hj => (safe j hj).trans (keep j hj)⟩
    · rw [List.length_cons];omega
    · intro i f ok
      refine (now.frame i f (ok.imp_right (fun no h => no (.tail _ h)))).trans
        (wire.frame i f (ok.imp_right ?_))
      intro no h
      exact no (List.mem_cons.mpr (.inl (List.mem_singleton.mp h)))
    · intro q hit
      rcases List.mem_cons.mp hit with rfl|mem
      · have outside : loc q∉(arc++right.head?.toList).map loc := by
          intro used
          obtain ⟨y,hy,eq⟩ := List.mem_map.mp used
          have m : y∈arc++right :=
            List.mem_append.mpr ((List.mem_append.mp hy).imp_right fun hm =>
              List.mem_of_mem_head? (Option.mem_toList.mp hm))
          have ny : y∈J.visible := full ▸ List.mem_append_right _ (.tail _ m)
          have nq : q∈J.visible := full ▸ List.mem_append_right _ List.mem_cons_self
          have eq' := st.unique _ (st.mem_visible ny) _ (st.mem_visible nq) eq
          subst y
          have nd : J.visible.Nodup :=
            (upperChain_increasing J.points).imp (fun h e => h.ne (congrArg Prod.fst e))
          rw [full,List.nodup_append,List.nodup_cons] at nd
          exact nd.2.1.1 m
        obtain ⟨v,rd,geom⟩ := wire.hit q (by simp)
        exact ⟨v,(now.frame _ _ (.inr outside)).trans rd,geom⟩
      exact now.hit _ mem

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
