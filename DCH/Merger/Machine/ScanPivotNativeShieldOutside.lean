module

public import DCH.Merger.Machine.ScanPivotNativeShieldBehind
import Mathlib.Tactic

/-! Both extreme tests follow the merger directory to one source endpoint each. An empty source takes the early exit. -/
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

namespace Zig.Shield
open March Memo Trim Glide Region Anchor Relay
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

def endpoint (back : Bool) {α : Type} (xs : List α) := if back then xs.getLast? else xs.head?

def endTest (back : Bool) : Small :=
  if back then behind 7 else .seq (Tangent.pair 7 4 false) (.branch (.less 2 3) no yes)

def checkEnd (g back : Bool) : Small := .seq (load 9 (SharedHandle.side g) 7)
  (.seq (load 7 (if back then 8 else 1) 7)
    (.branch (.equal 6 7) (if back then no else yes)
      (.seq (load 7 2 7) (endTest back))))

def sideOk (back : Bool) (edge : Option Point) (y : Point) (v : Option Point) :=
  if back then (∃x∈v,Behind edge x) else (∀x∈v,y.1≤x.1)

theorem end_exec (st : Staged w I dir l r A B loc I.visible)
    (cut : I.visible=left++p::y::right) (args : Site s loc left y w i dir)
    (pos : s.reg 7=.ptr (loc x)) (live : x∈I.points) (back : Bool) :
    Checks (endTest back) s (sideOk back left.getLast? y (some x)) := by
  cases back with
  | true => exact (behind_exec st cut args pos (by decide) live).iff (by simp [sideOk])
  | false =>
    have hy := upperVertices_subset _ (mem_upperChain.mp
      (advance_guard cut (show y∈(y::right).head? from rfl)).1)
    have run := Tangent.pair_exec (args.heap ▸ Tangent.fields st live)
      (args.heap ▸ Tangent.fields st hy) pos args.next (by decide) false
    have test : (Comparison.less 2 3).target (Tangent.pairOut s x y false)=some (decide (x.1<y.1)) := rfl
    refine Checks.then_do run (fixed_pair ..) (cond test ?_ ?_)
    · intro h
      exact decline ((fixed_pair ..).arg.trans args.arg) (by simp [sideOk,h.not_ge])
    · intro h
      exact accept (by simp [sideOk,le_of_not_gt h])

theorem end_read (thread : Thread h i A) (back : Bool) :
    FingerTree.Code.read h i (if back then 8 else 1)=some (word (endpoint back A)) := by
  cases back
  · change FingerTree.Code.read h i 1=some (word A.head?)
    rw [thread.forward.1];cases A <;> rfl
  · exact tailRead thread

theorem outside_exec (st : Staged w I dir l r A B loc I.visible)
    (cut : I.visible=left++p::y::right) (args : Site s loc left y w i dir)
    (g back : Bool) :
    Checks (checkEnd g back) s (sideOk back left.getLast? y (endpoint back (I.side g))) := by
  let b := s.put 7 (.ptr (headers l r g))
  have read : (load 9 (SharedHandle.side g) 7).exec s=some b :=
    load_exec args.root (args.heap ▸ st.directory.header g)
  have thread : Thread w.heap (headers l r g) (cells g A B) := by
    cases g <;> first |exact st.roots.leftSource|exact st.roots.rightSource
  have pts : (cells g A B).map Cell.point=I.side g := by cases g <;> first |exact st.left|exact st.right
  have head_ : endpoint back (I.side g)=(endpoint back (cells g A B)).map Cell.point := by
    cases back <;> simp [endpoint,←pts]
  rw [head_]
  let c := b.put 7 (word (endpoint back (cells g A B)))
  have next_ : (load 7 (if back then 8 else 1) 7).exec b=some c :=
    load_exec (i:=headers l r g) rfl (args.heap ▸ end_read thread back)
  have first : Fixed s b := fixed7 ..
  have second : Fixed b c := fixed7 ..
  have f := first.trans second
  have flag : (Comparison.equal 6 7).target c=some (decide (endpoint back (cells g A B)=none)) := by
    rw [Comparison.target,f.zero,args.zero,show c.reg 7=word (endpoint back (cells g A B)) from rfl]
    cases endpoint back (cells g A B) <;> simp [word]
  refine Checks.then_do read first (Checks.then_do next_ second (cond flag ?_ ?_))
  · intro h
    cases back
    · exact accept (by simp [h,sideOk])
    · exact decline (f.arg.trans args.arg) (by simp [h,sideOk])
  · intro h
    obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp h
    have here : x∈cells g A B := by
      cases back
      · exact List.mem_of_head? hx
      · exact List.mem_of_getLast? hx
    have member : x.point∈I.side g := pts ▸ List.mem_map_of_mem here
    have row := (st.stable.rows _ (List.mem_map_of_mem (Retained.side_in here))).1
    have addr : c.reg 7=.ptr x.addr := by simp [c,Store.put,hx,word]
    let t := c.put 7 (.ptr (loc x.point))
    have handle : (load 7 2 7).exec c=some t := load_exec addr (args.heap ▸ row)
    rw [hx]
    exact Checks.then_do handle (fixed7 ..) (end_exec st cut ((args.keep f).keep (fixed7 ..))
      rfl (Tangent.side_subset _ _ (List.mem_toFinset.mpr member)) back)

end Zig.Shield

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
