module

public import DCH.Merger.Machine.ScanPivotNativeZigLink
import Mathlib.Tactic

/-! The outer gate stops testing the opposing source as soon as its candidate reaches or passes the old left guard. It also handles a missing candidate or an absent guard. -/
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

namespace Zig
open March
variable {x y z q : Point} {edge prior : Option Point} {P Q seen skipped : List Point} {t : Local}

def gate : Small := .branch (.equal 4 0) no (.branch (.equal 5 0) yes
  (.seq (Tangent.pair 5 4 false) (.branch (.less 2 3) yes no)))

structure Args (s : Local) (loc : Point → ℕ) (left P : List Point) (y : Point) : Prop where
  zero : s.reg 0=.nil
  cur : s.reg 1=.ptr (loc y)
  cand : s.reg 4=Publish.encode loc P.getLast?
  base : s.reg 5=Publish.encode loc left.getLast?

theorem Args.keep (arg : Args s loc left P y) (f : Fixed s t) : Args t loc left P y :=
  ⟨(f.preserved 0 (by decide)).trans arg.zero,f.right.trans arg.cur,
    (f.preserved 4 (by decide)).trans arg.cand,(f.preserved 5 (by decide)).trans arg.base⟩

theorem Slice.bound (site : Slice J left arc right d P Q y)
    (hx : x∈left.getLast?) : x∈J.visible :=
  site.cut ▸ List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_getLast? hx))

theorem Slice.member (site : Slice J left arc right d P Q y) (hz : z∈P) : z∈J.points :=
  Tangent.side_subset J d (List.mem_toFinset.mpr (site.candidates _ hz))

theorem Args.pair (arg : Args s loc left (P++[x]) y) (site : Slice J left arc right d (P++[x]) Q y)
    (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap) :
    Pair s loc x y :=
  ⟨arg.zero,by simpa [Publish.encode] using arg.cand,arg.cur,
    heap ▸ Tangent.fields st (site.member (by simp)),
    heap ▸ Tangent.fields st (upperVertices_subset _ (mem_upperChain.mp site.visible))⟩

theorem gate_exec (site : Slice J left arc right d P Q y)
    (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap) (arg : Args s loc left P y) :
    Tests gate s (openLeft left.getLast? P) := by
  have none_ : (Comparison.equal 4 0).target s=some (decide (P.getLast?=none)) := by
    rw [Comparison.target,arg.cand,arg.zero]
    cases P.getLast? <;> simp [Publish.encode]
  refine check_if none_ (fun empty => (reject arg.cur).weaken (by simp [openLeft,empty])) ?_
  intro pos
  obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp pos
  have check : (Comparison.equal 5 0).target s=some (decide (left.getLast?=none)) := by
    rw [Comparison.target,arg.base,arg.zero]
    cases left.getLast? <;> simp [Publish.encode]
  refine check_if check (fun empty => accept.weaken (by simp [openLeft,hx,empty,Live])) ?_
  intro low
  obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp low
  have locX : s.reg 4=.ptr (loc x) := by rw [arg.cand,hx];rfl
  have locZ : s.reg 5=.ptr (loc z) := by rw [arg.base,hz];rfl
  have at_ q (m : q∈J.points) : Tangent.At s.heap (loc q) q := heap ▸ Tangent.fields st m
  let m := Tangent.pairOut s z x false
  have read : (Tangent.pair 5 4 false).exec s=some m :=
    Tangent.pair_exec (at_ z (upperVertices_subset _ (mem_upperChain.mp (site.bound hz))))
      (at_ _ (site.member (List.mem_of_getLast? hx))) locZ locX (by decide) _
  have fixed : Fixed s m := Fixed.pair ..
  have cmp : (Comparison.less 2 3).target m=some (decide (z.1<x.1)) := rfl
  refine Tests.after (check_if cmp ?_ ?_) read fixed
  · intro lt
    exact accept.weaken (by simp [openLeft,Live,hx,hz,lt])
  · intro bad
    exact (reject (fixed.right.trans arg.cur)).weaken (by simp [openLeft,Live,hx,hz,bad])

end Zig

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
