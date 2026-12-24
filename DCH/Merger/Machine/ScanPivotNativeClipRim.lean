module

public import DCH.Merger.Machine.ScanPivotNativeClipRepair
import Mathlib.Tactic

/-! At the unbounded right rim, the inserted chain's greatest column either lies beyond the left guard or all insertions are hidden. Compare these columns directly and reuse the same backward scan as for a finite right endpoint. -/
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

namespace Clip
variable {q : Point} {mid : List Point} {edge : Option Point}

def farther (edge : Option Point) (q : Point) : Option Point :=
  match edge with
  | none => some q
  | some a => if a.1<q.1 then some q else some a

theorem farthest (cut : J.visible=left++mid++arc)
    (shape : mid=L ∨ arc=[] ∧ mid⊆L) (last : L.getLast?=some q)
    (members : ∀x∈L,x∈J.points) (order : L.Pairwise fun x y => x.1<y.1) :
    farther left.getLast? q=(left++mid).getLast? := by
  have hq := members q (List.mem_of_getLast? last)
  by_cases ne : mid=[]
  · subst mid
    have done_ : arc=[] := shape.elim (fun eq => False.elim (by rw [←eq] at last;contradiction)) And.left
    have eq : J.visible=left := by simpa [done_] using cut
    rw [List.append_nil]
    cases e : left.getLast? with
    | none =>
      have empty := no_last (S:=J.points) (by change J.visible.getLast?=none;rw [eq,e])
      simp [empty] at hq
    | some a =>
      have m := lastAt_iff (S:=J.points) (p:=a)
      have top := (m.mp (show J.visible.getLast?=some a by rw [eq,e])).2 q hq
      simp [farther,top.1.not_gt]
  have end_ : mid.getLast?=some q := by
    rcases shape with rfl|⟨rfl,sub⟩
    · exact last
    have top : LastAt J.points (mid.getLast ne) := (lastAt_iff (S:=J.points)).mp (by
      change J.visible.getLast?=_
      rw [cut,List.append_nil,List.getLast?_append_of_ne_nil _ ne,List.getLast?_eq_some_getLast ne])
    have member := sub (List.getLast_mem ne)
    obtain ⟨pre,eq⟩ := List.getLast?_eq_some_iff.mp last
    rw [eq] at order member
    rcases List.mem_append.mp member with old|same
    · exact False.elim ((top.2 q hq).1.not_gt
        ((List.pairwise_append.mp order).2.2 _ old _ List.mem_cons_self))
    · rw [List.getLast?_eq_some_getLast ne,List.mem_singleton.mp same]
  rw [List.getLast?_append_of_ne_nil _ ne,end_]
  cases e : left.getLast? with
  | none => rfl
  | some a =>
    have inc := upperChain_increasing J.points
    change List.Pairwise _ J.visible at inc
    rw [cut] at inc
    have lt : a.1<q.1 := (List.pairwise_append.mp (List.pairwise_append.mp inc).1).2.2
      a (List.mem_of_getLast? e) q (List.mem_of_getLast? end_)
    simp [farther,lt]

def compareLast : Small := .branch (.equal 4 0) .skip
  (.seq (Tangent.pair 4 8 false) (.branch (.less 2 3) .skip (assign (.copy 4 8))))

theorem compareLast_exec (nil_ : s.reg 0=.nil) (low : s.reg 4=Publish.encode loc edge)
    (final : s.reg 8=.ptr (loc q)) (a : ∀x∈edge,Tangent.At s.heap (loc x) x)
    (b : Tangent.At s.heap (loc q) q) :
    ∃t,compareLast.exec s=some t ∧ Tangent.Frame s t ∧ t.reg 8=Publish.encode loc (farther edge q) := by
  cases edge with
  | none =>
    exact ⟨s,by simp [compareLast,Script.exec,Comparison.target,low,nil_,Publish.encode],
      ⟨rfl,fun _ _ => rfl⟩,final⟩
  | some x =>
    let m := Tangent.pairOut s x q false
    have first : (Tangent.pair 4 8 false).exec s=some m :=
      Tangent.pair_exec (i:=4) (j:=8) (a x rfl) b low final (by decide) _
    have fr : Tangent.Frame s m := by
      refine ⟨rfl,?_⟩
      intro j hj
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl|rfl|rfl|rfl <;> rfl
    have guard_ : (Comparison.equal 4 0).target s=some false := by
      simp [Comparison.target,low,nil_,Publish.encode]
    have check : (Comparison.less 2 3).target m=some (decide (x.1<q.1)) := rfl
    by_cases lt : x.1<q.1
    · refine ⟨m,?_,fr,?_⟩
      · simp [compareLast,Script.exec,guard_,first,check,lt]
      · rw [farther,ite_eq_left lt];exact final
    · refine ⟨m.put 8 (m.reg 4),?_,fr.trans ⟨rfl,?_⟩,?_⟩
      · simp [compareLast,Script.exec,guard_,first,check,lt,assign,Atom.exec,Assignment.eval]
      · intro j hj
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl|rfl|rfl|rfl <;> rfl
      · simp [farther,lt,Store.put,fr.preserved 4 (by decide),low]

def rim (d : Bool) : Routine 10 9 := .seq 0 ((Mark.ends d).code 0) (compareLast.code 0)

theorem rim_runs (update : Updated D d a w I dir l r A B es p L pre old post xs loc)
    (snap : Snapshot D h w dir l r first_ second_ I d p L left [] loc)
    (nonempty : L≠[]) (report : fresh_=mid++arc) (shape : mid=L ∨ arc=[] ∧ mid⊆L) :
    let s : Local := ⟨w.regs,w.heap⟩
    ∃t,(rim d).Runs s t (40+82*L.length) s.size ∧ Picked s t loc left mid := by
  let s : Local := ⟨w.regs,w.heap⟩
  have ne : xs≠[] := fun eq => nonempty (by rw [←update.inserts,eq];rfl)
  obtain ⟨z,ev,heap,_,hi,_,fixed⟩ := Mark.ends_exec update (List.head?_eq_some_head ne)
    (List.getLast?_eq_some_getLast ne)
  have first := ((Mark.ends d).sound 0 ev).1
  have last : L.getLast?=some (xs.getLast ne).point := by
    rw [←update.inserts,List.getLast?_map,List.getLast?_eq_some_getLast ne];rfl
  have old_ x (hx : x∈left.getLast?) : x∈(target_).points :=
    upperVertices_subset _ (mem_upperChain.mp (show x∈(target_).visible from
      snap.now ▸ List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_getLast? hx))))
  have facts_ := facts update
  have cut : (target_).visible=left++mid++arc := by simp [snap.now,report]
  have win := farthest cut shape last facts_.members facts_.increasing
  have at_ x (hx : x∈(target_).points) : Tangent.At z.heap (loc x) x := heap ▸ Tangent.fields snap.staged hx
  obtain ⟨t,end_,fr,final⟩ := compareLast_exec (s:=z) ((fixed 0 (by decide)).trans snap.nil_)
    ((fixed 4 (by decide)).trans snap.lo) hi (fun _ h => at_ _ (old_ _ h))
    (at_ _ (facts_.members _ (List.mem_of_getLast? last)))
  rw [win] at final
  exact ⟨t,(Routine.seq_runs 0 first (compareLast.sound 0 end_).1).mono
    (le_trans (show (Mark.ends d).cost+1+compareLast.cost≤40 by cases d <;> decide) (by omega))
    (max_le le_rfl first.output_size),Tangent.Frame.trans ⟨heap,fixed⟩ fr,final⟩

end Clip

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
