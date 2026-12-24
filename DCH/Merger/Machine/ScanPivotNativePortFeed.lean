module

public import DCH.Merger.Machine.ScanPivotNativePortWrite
import Mathlib.Tactic

/-! The channel consumes a report of arbitrary length and order of source switches, preserving all rows outside the exact publication window. -/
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

namespace Zig.Port
open March Trim
open Glide (follow follow_start)
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

theorem feed (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (cut : J.visible=left++arc++right) (zero : s.reg 0=.nil)
    (cur : s.reg 1=Publish.encode loc left.getLast?)
    (high : s.reg 5=Publish.encode loc right.head?) :
    ∃t,Feed s (arc.map loc) t ((arc.length+1)*fee) ∧
      Wired w.heap t.heap J loc (arc++right.head?.toList) ∧ saved s t := by
  induction arc generalizing left s w with
  | nil =>
    obtain ⟨t,act,wire,frame,_⟩ := one st heap (by simpa using cut) zero cur high
    exact ⟨t,by simpa using Feed.end_ act,wire,frame⟩
  | cons x arc ih =>
    have full : J.visible=left++x::(arc++right) := by simpa using cut
    obtain ⟨t,act,wire,keep,at_⟩ := one st heap full zero cur (word:=.ptr (loc x)) rfl
    change Wired _ _ _ _ [x] at wire
    have after_ : J.visible=(left++[x])++arc++right := by simpa using cut
    obtain ⟨u,rest,now,safe⟩ := ih (s:=t) (wire.staged st) rfl after_
      ((keep 0 (by decide)).trans zero) (by simpa [Publish.encode] using at_) ((keep 5 (by decide)).trans high)
    refine ⟨u,?_,⟨now.keys.trans wire.keys,?_,?_⟩,fun j hj => (safe j hj).trans (keep j hj)⟩
    · rw [List.length_cons,Nat.succ_mul,Nat.add_comm _ fee]
      exact Feed.cons act rest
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

theorem repair (snap : Snapshot D h w dir l r A B I d p L left right loc)
    (legal : LegalReplace I d p L) (missing : p∉(target_).points) (dis : exclusive target_) :
    ∃m : Memory,Feed (begins ⟨w.regs,w.heap⟩) ((fresh_).map loc) ⟨m.regs,m.heap⟩
      (((fresh_).length+1)*fee) ∧ Repaired w m target_ loc := by
  obtain ⟨t,go,wire,keep⟩ := feed (s:=begins ⟨w.regs,w.heap⟩) snap.staged rfl snap.now snap.nil_
    snap.lo snap.hi
  refine ⟨⟨t.reg,t.heap⟩,go,Mark.final_wiring snap legal missing dis wire.keys ?_ wire.frame wire.hit⟩
  intro j hj
  change t.reg j=_
  rw [keep j hj]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl <;> rfl
end Zig.Port

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
